#!/usr/bin/env python3
"""launch.py <job script> <instance type> <max minutes> <run name> [NAME=file ...]
Runs one job on a fresh Ubuntu 24.04 machine: no login, no inbound access, no role. Inputs and the result
archive go through time-limited links. The machine terminates itself at the end or at the time limit."""
import os, sys, pathlib, boto3
from botocore.config import Config
job, itype, mins, run, *inputs = sys.argv[1:]; mins = int(mins)
B, P = os.environ["XC_BUCKET"], f"x86-crosscheck/{run}/"
reg = "us-east-1"; ses = boto3.Session(profile_name=os.environ.get("AWS_PROFILE"), region_name=reg)
s3 = ses.client("s3", config=Config(signature_version="s3v4")); ec2 = ses.client("ec2")
link = lambda op, k: s3.generate_presigned_url(op, Params={"Bucket": B, "Key": P + k}, ExpiresIn=(mins + 30) * 60)
env = []
for i in inputs:
    n, f = i.split("=", 1); s3.upload_file(f, B, P + pathlib.Path(f).name); env.append(f"export {n}='{link('get_object', pathlib.Path(f).name)}'")
s3.upload_file(job, B, P + "job.sh")
ud = f"""#!/bin/bash
shutdown -h +{mins}
{chr(10).join(env)}
curl -fsSL -o /root/job.sh '{link('get_object', 'job.sh')}'
( while sleep 120; do curl -fsS -T /work/out/summary.txt '{link('put_object', 'summary.txt')}'; done ) >/dev/null 2>&1 &
bash /root/job.sh
tar -C /work -czf /root/out.tgz out
curl -fsS --retry 5 -T /root/out.tgz '{link('put_object', 'out.tgz')}'
curl -fsS -T /work/out/summary.txt '{link('put_object', 'summary.txt')}'
shutdown -h now
"""
ami = ses.client("ssm").get_parameter(Name="/aws/service/canonical/ubuntu/server/24.04/stable/current/amd64/hvm/ebs-gp3/ami-id")["Parameter"]["Value"]
tags = [{"Key": "Name", "Value": f"x86-crosscheck-{run}"}, {"Key": "Project", "Value": "x86-crosscheck"}, {"Key": "AutoTerminate", "Value": f"{mins}m"}]
r = ec2.run_instances(ImageId=ami, InstanceType=itype, MinCount=1, MaxCount=1, UserData=ud, SubnetId=os.environ["XC_SUBNET"],
    SecurityGroupIds=[os.environ["XC_SG"]], InstanceInitiatedShutdownBehavior="terminate", MetadataOptions={"HttpTokens": "required"},
    BlockDeviceMappings=[{"DeviceName": "/dev/sda1", "Ebs": {"VolumeSize": 40, "VolumeType": "gp3", "DeleteOnTermination": True, "Encrypted": True}}],
    TagSpecifications=[{"ResourceType": t, "Tags": tags} for t in ("instance", "volume")])
print(r["Instances"][0]["InstanceId"], itype, ami, f"s3://{B}/{P}")
