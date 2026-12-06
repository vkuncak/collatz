"""Replay the concrete correlated-count investigation one step at a time."""
import json
from pathlib import Path

source=Path(__file__).with_name("scaling_replay.json")
saved=json.loads(source.read_text())
for check in saved["checks"]:
    n=(1<<check["L"])-check["c"]
    steps=odd=0
    while n!=1 and steps<=check["shortcut_steps"]:
        if n&1:
            n=(3*n+1)//2
            odd+=1
        else:
            n//=2
        steps+=1
    assert n==1 and steps==check["shortcut_steps"] and odd==check["odd_steps"]
print(json.dumps({"status":"passed","elementary_full_trajectories":len(saved["checks"])}))
