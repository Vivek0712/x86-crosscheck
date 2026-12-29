#!/usr/bin/env python3
"""controls.py RUNNER --forms FORMS.tsv --work DIR [--through "COMMAND"]

Runs before any real case. Status 0 only if everything below holds.
  1. Self-tests: instructions whose full end state was worked out by hand from the manuals, not taken from a model.
  2. Refusals: cases that must come back as "not-run".
  3. Planted errors in the case: the runner gets a case with one thing changed, and the judge must not say "both".
  4. Planted errors in the observation: one thing changed after the run, same demand.
  5. The judge alone: masks of undefined flags, one-sided sets, missing or incomplete sets.
--through puts words in front of the runner's command line (used for emulators).
"""
import argparse, copy, json, pathlib, shlex, subprocess, sys

from cases import REGS, case_id, ident, normal, pack
from judge import judge

CF, PF, AF, ZF, SF, OF = 1, 2, 4, 8, 16, 32
ALL, TOP, MAX = 63, 2**63, 2**64 - 1
RIP, DATA = 0x401000, 0x20000
FORMS_EXTRA = ["xchgq r64,m64"]                        # not one of Doppio's forms; only these tests may run it


def page(base, over=None, perm="rw-", fill=0):
    return {"base": hex(base), "perm": perm, "fill": fill, "over": [[hex(a), v] for a, v in (over or {}).items()]}


def quad(at, v):
    return {at + i: v >> 8 * i & 255 for i in range(8)}


def state(regs=None, flags=0, rip=RIP, mem=None, df=False):
    r = {"rsp": DATA + 0x800, "rsi": DATA + 0x100, "r15": 0x1515151515151515} | (regs or {})
    return {"regs": {k: hex(v) for k, v in r.items()}, "rip": hex(rip), "flags": flags, "df": df,
            "mem": [page(DATA)] if mem is None else mem}


# name, bytes, start state, expected: regs that change, rip, flags, bytes that change, or a fault.
# `any` lists flags that the manuals leave undefined here.
TESTS = [
    ("add, carry out", "4801d8", state({"rax": MAX, "rbx": 1}), dict(regs={"rax": 0}, next=3, flags=CF | PF | AF | ZF)),
    ("add, signed overflow", "4801d8", state({"rax": TOP - 1, "rbx": 1}, CF | ZF), dict(regs={"rax": TOP}, next=3, flags=PF | AF | SF | OF)),
    ("adc with the carry", "4811d8", state({"rax": 5, "rbx": 3}, CF), dict(regs={"rax": 9}, next=3, flags=PF)),
    ("cmp, borrow", "4839d8", state({"rax": 0, "rbx": 1}), dict(next=3, flags=CF | PF | AF | SF)),
    ("32-bit mov clears the upper half", "89d8", state({"rax": MAX, "rbx": 0x123456789ABCDEF}, ALL), dict(regs={"rax": 0x89ABCDEF}, next=2, flags=ALL)),
    ("16-bit mov keeps the rest", "6689d8", state({"rax": MAX, "rbx": 0x1234}, ALL), dict(regs={"rax": 0xFFFFFFFFFFFF1234}, next=3, flags=ALL)),
    ("setne ah", "0f95c4", state({"rax": MAX}), dict(regs={"rax": 0xFFFFFFFFFFFF01FF}, next=3, flags=0)),
    ("shift by 0 keeps the flags", "48d3e0", state({"rax": TOP | 5, "rcx": 0}, ALL), dict(next=3, flags=ALL)),
    ("shift by 64 is a shift by 0", "48d3e0", state({"rax": TOP | 5, "rcx": 64}, CF | OF), dict(next=3, flags=CF | OF)),
    ("32-bit shift by 0 clears the upper half", "d3e0", state({"rax": MAX, "rcx": 32}, ZF), dict(regs={"rax": 0xFFFFFFFF}, next=2, flags=ZF)),
    ("shift by 1", "48d1e8", state({"rax": TOP | 1}), dict(regs={"rax": TOP >> 1}, next=3, flags=CF | PF | OF, any=AF)),
    ("cmov not taken, 32 bits, clears the upper half", "0f43c3", state({"rax": MAX, "rbx": 7}, CF), dict(regs={"rax": 0xFFFFFFFF}, next=3, flags=CF)),
    ("cmov taken", "0f43c3", state({"rax": MAX, "rbx": 7}, 0), dict(regs={"rax": 7}, next=3, flags=0)),
    ("bsr", "480fbdc3", state({"rax": MAX, "rbx": 0x10}, ZF), dict(regs={"rax": 4}, next=4, flags=0, any=CF | PF | AF | SF | OF)),
    ("mul", "48f7e3", state({"rax": MAX, "rbx": 2, "rdx": 9}), dict(regs={"rax": MAX - 1, "rdx": 1}, next=3, flags=CF | OF, any=PF | AF | ZF | SF)),
    ("div", "48f7f1", state({"rax": 100, "rcx": 7, "rdx": 0}), dict(regs={"rax": 14, "rdx": 2}, next=3, flags=0, any=ALL)),
    ("div by zero", "48f7f1", state({"rax": 100, "rcx": 0, "rdx": 0}), dict(fault="divide")),
    ("div, quotient too large", "48f7f1", state({"rax": 0, "rcx": 1, "rdx": 1}), dict(fault="divide")),
    ("push rsp stores the old rsp", "54", state({"rsp": 0x20808}), dict(regs={"rsp": 0x20800}, next=1, flags=0, changed={0x20800: 8, 0x20801: 8, 0x20802: 2})),
    ("push imm is sign-extended", "6afe", state(), dict(regs={"rsp": 0x207F8}, next=2, flags=0, changed=quad(0x207F8, MAX - 1))),
    ("pop rsp", "5c", state(mem=[page(DATA, quad(0x20800, 0x1122334455))]), dict(regs={"rsp": 0x1122334455}, next=1, flags=0)),
    ("call", "e810000000", state(), dict(regs={"rsp": 0x207F8}, rip=RIP + 0x15, flags=0, changed={0x207F8: 5, 0x207F9: 0x10, 0x207FA: 0x40})),
    ("ret", "c3", state({}, ALL, mem=[page(DATA, quad(0x20800, 0x123456789A))]), dict(regs={"rsp": 0x20808}, rip=0x123456789A, flags=ALL)),
    ("jump to itself", "ebfe", state(), dict(rip=RIP, flags=0)),
    ("je taken", "7410", state({}, ZF), dict(rip=RIP + 0x12, flags=ZF)),
    ("je not taken", "7410", state({}, CF), dict(next=2, flags=CF)),
    ("je backwards, 32-bit distance", "0f8400ffffff", state({}, ZF), dict(rip=RIP + 6 - 0x100, flags=ZF)),
    ("load", "488b06", state(mem=[page(DATA, quad(0x20100, 0x1122334455667788))]), dict(regs={"rax": 0x1122334455667788}, next=3, flags=0)),
    ("load counted from rip", "488b05f90f0000", state(mem=[page(0x402000, quad(0x402000, 0xABCDEF))]), dict(regs={"rax": 0xABCDEF}, next=7, flags=0)),
    ("store across two pages", "488906", state({"rax": 0x0807060504030201, "rsi": 0x20FFC}, mem=[page(DATA), page(DATA + 0x1000)]),
     dict(next=3, flags=0, changed={0x20FFC + i: i + 1 for i in range(8)})),
    ("add to memory", "48010e", state({"rcx": 1}, mem=[page(DATA, quad(0x20100, 0xFF))]), dict(next=3, flags=PF | AF, changed={0x20100: 0, 0x20101: 1})),
    ("xchg with memory", "48871e", state({"rbx": 0x0101}, ALL, mem=[page(DATA, quad(0x20100, 0x0202))]),
     dict(regs={"rbx": 0x0202}, next=3, flags=ALL, changed={0x20100: 1, 0x20101: 1})),
    ("DF stays set", "4801d8", state({"rax": 1, "rbx": 2}, df=True), dict(regs={"rax": 3}, next=3, flags=PF, df=True)),
    ("lea touches no memory", "488d06", state({"rsi": 0x900000}, ALL), dict(regs={"rax": 0x900000}, next=3, flags=ALL)),
    ("prefetch of an unmapped address", "0f180e", state({"rsi": 0x900000}, ALL), dict(next=3, flags=ALL)),
    ("code across two pages", "4801d8", state({"rax": 1, "rbx": 1}, rip=0x401FFE), dict(regs={"rax": 2}, next=3, flags=0)),
    ("load, not mapped", "488b06", state({"rsi": 0x900000}), dict(fault="memory", addr=0x900000)),
    ("load that runs into an unmapped page", "488b06", state({"rsi": 0x20FFC}), dict(fault="memory")),
    ("cmov not taken still loads", "480f4406", state({"rsi": 0x900000}, 0), dict(fault="memory", addr=0x900000)),
    ("store to a page without w", "488906", state(mem=[page(DATA, perm="r--")]), dict(fault="memory", addr=0x20100)),
    ("load from a page without rights", "488b06", state(mem=[page(DATA, perm="---")]), dict(fault="memory", addr=0x20100)),
    ("load, not canonical", "488b06", state({"rsi": 0x800000000000}), dict(fault="memory")),
    ("push, not canonical", "50", state({"rsp": 0x800000001000}), dict(fault="memory")),
]

REFUSED = [
    ("syscall", "0f05", state(), "not an instruction of the table"),
    ("popfq", "9d", state(), "not an instruction of the table"),
    ("cpuid", "0fa2", state(), "not an instruction of the table"),
    ("lock add", "f048010e", state(), "not an instruction of the table"),
    ("a form Doppio does not use", "08d8", state(), "not in the list"),
    ("a byte too many", "4801d890", state(), "bytes long"),
    ("a page of the kernel", "4801d8", state(mem=[page(0xFFFF800000000000)]), "outside user space"),
    ("the vsyscall page", "488b06", state({"rsi": 0xFFFFFFFFFF600000}), "vsyscall"),
    ("w without r", "4801d8", state(mem=[page(DATA, perm="-w-")]), "rights"),
    ("a load from code that the case does not map", "488b06", state({"rsi": RIP + 8}), "code page"),
    ("a load of code bytes that the case's memory lacks", "488b06", state({"rsi": RIP}, mem=[page(RIP)]), "other bytes"),
    ("a page twice", "4801d8", state(mem=[page(DATA), page(DATA)]), "a page twice"),
]


def outcome(s, x):
    """The end state that a test expects, in the form of a model outcome."""
    regs = {r: s["regs"].get(r, "0x0") for r in REGS} | {k: hex(v) for k, v in x.get("regs", {}).items()}
    rip = x["rip"] if "rip" in x else int(s["rip"], 16) + x["next"]
    mask = sum(1 << i for i in range(64) if (i ^ x["flags"]) & ~x.get("any", 0) & 63 == 0)
    return {"regs": regs, "rip": hex(rip), "df": x.get("df", False), "frame": True, "flagset": hex(mask),
            "changed": [[hex(a), v] for a, v in sorted(x.get("changed", {}).items())]}


def answer(s, x):
    if "fault" in x:
        return {"complete": True, "faults": [x["fault"]], "nexts": []}
    return {"complete": True, "faults": [], "nexts": [outcome(s, x)]}


def record(code, s, x, y=None):
    return {"bytes": code, "state": s, "kraken": answer(s, x), "rattle": answer(s, y or x)}


class Log:
    def __init__(self, path):
        self.file, self.bad, self.n = open(path, "w"), [], 0

    def check(self, kind, name, ok, note=None):
        self.n += 1
        self.file.write(json.dumps({"kind": kind, "name": name, "ok": ok, "note": note}) + "\n")
        if not ok:
            self.bad.append(f"{kind}: {name}")
            print(f"FAIL  {kind}: {name}: {json.dumps(note)[:600]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("runner")
    ap.add_argument("--forms", required=True)
    ap.add_argument("--work", required=True)
    ap.add_argument("--through", default="")
    a = ap.parse_args()
    work = pathlib.Path(a.work)
    work.mkdir(parents=True, exist_ok=True)
    log = Log(work / "controls.jsonl")

    def run(cases, name):
        with open(work / f"{name}.bin", "wb") as f:
            f.write(b"XCPU0001" + b"".join(pack(normal(c, s), i) for i, (c, s) in enumerate(cases)))
        allow = [y for x in FORMS_EXTRA for y in ("--allow", x)]
        r = subprocess.run([*shlex.split(a.through), a.runner, "--forms", a.forms, *allow, "--repeat", "2", str(work / f"{name}.bin")],
                           capture_output=True, text=True)
        (work / f"{name}.jsonl").write_text(r.stdout)
        if r.returncode:
            sys.exit(f"runner status {r.returncode}: {r.stderr[-2000:]}")
        got = {}
        for l in r.stdout.splitlines():
            o = json.loads(l)
            got.setdefault(o["number"], []).append(o)
        return [got.get(i, []) for i in range(len(cases))]

    # 1. Self-tests. Exactly one outcome in two runs, a member of the hand-made set, and for faults an unchanged state.
    seen = run([(c, s) for _, c, s, _ in TESTS], "selftest")
    good = {}
    for (name, code, s, x), obs in zip(TESTS, seen):
        rec, ok = record(code, s, x), len(obs) == 1
        if ok:
            o = obs[0]
            ok = o["id"] == case_id(code, s) and judge(o, rec)["verdict"] == "both"
            if ok and "fault" in x:
                ok = o["changed"] == [] and o["rip"] == s["rip"] and all(int(o["regs"][r], 16) == int(s["regs"].get(r, "0"), 16) for r in REGS)
                ok = ok and ("addr" not in x or int(o["addr"], 16) == x["addr"])
        log.check("self-test", name, ok, {"seen": obs, "expected": rec["kraken"]})
        if ok:
            good[name] = (obs[0], rec)

    # 2. Refusals.
    for (name, code, s, why), obs in zip(REFUSED, run([(c, s) for _, c, s, _ in REFUSED], "refused")):
        ok = len(obs) == 1 and obs[0]["status"] == "not-run" and why in obs[0]["reason"] and judge(obs[0], record("90", state(), TESTS[0][3]))["verdict"] == "not-run"
        log.check("refusal", name, ok, obs)

    # 3. Planted errors in the case. The processor runs the changed case; the judge gets the sets of the unchanged one.
    by = {t[0]: t for t in TESTS}
    changed = [
        ("sub instead of add", "add, signed overflow", "4829d8", {}),
        ("another source register", "add, signed overflow", "4801f8", {}),
        ("32-bit width instead of 64", "add, carry out", "01d8", {"regs": {"rax": hex(MAX), "rbx": "0x2"}}),
        ("input off by one", "add, carry out", None, {"regs": {"rax": hex(MAX - 1), "rbx": "0x1"}}),
        ("carry in lost", "adc with the carry", None, {"flags": 0}),
        ("count 1 instead of 0", "shift by 0 keeps the flags", None, {"regs": {"rax": hex(TOP | 5), "rcx": "0x1"}}),
        ("condition turned round", "je taken", "7510", {}),
        ("divisor 1 instead of 0", "div by zero", None, {"regs": {"rax": "0x64", "rcx": "0x1"}}),
        ("page mapped after all", "load, not mapped", None, {"mem": [page(DATA), page(0x900000)]}),
        ("page writable after all", "store to a page without w", None, {"mem": [page(DATA)], "regs": {"rax": "0x1", "rsi": "0x20100"}}),
        ("another byte in memory", "load", None, {"mem": [page(DATA, quad(0x20100, 0x1122334455667789))]}),
        ("instruction at another address", "call", None, {"rip": hex(RIP + 0x10)}),
        ("DF clear instead of set", "DF stays set", None, {"df": False}),
    ]
    tampered = []
    for name, base, code, change in changed:
        _, c, s, _ = by[base]
        tampered.append((code or c, copy.deepcopy(s) | {k: (s["regs"] | v if k == "regs" else v) for k, v in change.items()}))
    for (name, base, *_), obs in zip(changed, run(tampered, "tampered")):
        _, c, s, x = by[base]
        ok = len(obs) == 1 and obs[0]["status"] in ("ok", "fault") and judge(obs[0], record(c, s, x))["verdict"] == "neither"
        log.check("planted in the case", name, ok, obs)
        log.check("planted in the case", name + " (id differs)", bool(obs) and obs[0]["id"] != case_id(c, s))

    # 4. Planted errors in the observation.
    def plant(name, base, f, want="neither"):
        if base not in good:
            return log.check("planted in the observation", name, False, "its self-test failed")
        o, rec = copy.deepcopy(good[base])
        o = f(o) or o
        v = judge(o, rec)
        log.check("planted in the observation", name, v["verdict"] == want, v)

    def put(o, k, v):
        o[k] = v
    plant("one register bit", "add, carry out", lambda o: put(o["regs"], "rax", "0x1"))
    plant("a register that the instruction does not name", "add, carry out", lambda o: put(o["regs"], "r15", "0x0"))
    plant("upper half not cleared", "32-bit mov clears the upper half", lambda o: put(o["regs"], "rax", "0xffffffff89abcdef"))
    plant("upper half not cleared, cmov not taken", "cmov not taken, 32 bits, clears the upper half", lambda o: put(o["regs"], "rax", hex(MAX)))
    plant("carry flag", "add, carry out", lambda o: put(o, "flags", o["flags"] ^ CF))
    plant("flags cleared by a shift by 0", "shift by 0 keeps the flags", lambda o: put(o, "flags", 0))
    plant("a defined flag next to undefined ones", "bsr", lambda o: put(o, "flags", o["flags"] ^ ZF))
    plant("an undefined flag (allowed)", "bsr", lambda o: put(o, "flags", o["flags"] ^ CF), "both")
    plant("DF", "DF stays set", lambda o: put(o, "df", False))
    plant("rip off by one", "load", lambda o: put(o, "rip", hex(RIP + 4)))
    plant("a stored byte lost", "push rsp stores the old rsp", lambda o: put(o, "changed", o["changed"][1:]))
    plant("a stored byte with another value", "xchg with memory", lambda o: put(o, "changed", [[o["changed"][0][0], 77]] + o["changed"][1:]))
    plant("a byte stored elsewhere", "load", lambda o: put(o, "changed", [["0x20fff", 1]]))
    plant("a fault of the wrong kind", "div by zero", lambda o: put(o, "fault", "memory"))
    plant("a fault dropped", "load, not mapped", lambda o: put(o, "status", "ok"))
    plant("a fault invented", "load", lambda o: o | {"status": "fault", "fault": "memory"})
    plant("frame changed", "add, carry out", lambda o: put(o, "frame", False))
    plant("not-run is not agreement", "add, carry out", lambda o: o | {"status": "not-run", "reason": "planted"}, "not-run")

    # 5. The judge alone, with sets that differ.
    s, x = by["add, carry out"][2:]
    o = {"id": "", "form": "", "run": 0, "status": "ok", "flags": x["flags"], **{k: v for k, v in outcome(s, x).items() if k != "flagset"}}
    other = x | {"flags": 0}
    for name, rec, want in [
        ("only Kraken's", record("", s, x, other), "only-kraken"), ("only Rattle's", record("", s, other, x), "only-rattle"),
        ("neither", record("", s, other, other), "neither"), ("both", record("", s, x), "both"), ("no record", None, "not-judged"),
        ("record without sets", {"bytes": "", "state": s}, "not-judged"),
        ("a model skipped", record("", s, x) | {"kraken": {"skip": "unimplemented", "note": ""}}, "not-judged"),
        ("incomplete set without the outcome", record("", s, x) | {"rattle": answer(s, other) | {"complete": False}}, "not-judged"),
        ("incomplete set with the outcome", record("", s, x) | {"rattle": answer(s, x) | {"complete": False}}, "both"),
        ("empty set", record("", s, x) | {"kraken": {"complete": True, "faults": [], "nexts": []}}, "not-judged")]:
        v = judge(o, rec)
        log.check("judge", name, v["verdict"] == want, v)
    v = judge(o, record("", s, {"fault": "memory"}, x))
    log.check("judge", "a refusal by Kraken is marked", v["verdict"] == "only-rattle" and "kraken-refuses" in v["tags"], v)
    same = [ident(normal("48 01 D8", {"regs": {"rax": 5}})), ident(normal("4801d8", {"regs": {"rax": "0x5", "rbx": "0x0"}, "flags": 0, "mem": []}))]
    log.check("judge", "the id does not depend on the spelling", same[0] == same[1])

    log.file.close()
    print(json.dumps({"checks": log.n, "failed": len(log.bad), "self_tests": len(TESTS), "refusals": len(REFUSED), "failures": log.bad}))
    return 1 if log.bad else 0


if __name__ == "__main__":
    sys.exit(main())
