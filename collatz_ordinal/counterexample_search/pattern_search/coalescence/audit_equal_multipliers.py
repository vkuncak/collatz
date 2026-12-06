#!/usr/bin/env python3
"""Check equal-slope uniform smaller mergers in the same finite word scope."""
import json
from pathlib import Path
from coalescence_filters import words


def main():
    phases={}
    for c in (1,5,17):
        z=-c;odds=0;b=0
        for j in range(1,23):
            if z&1:
                z=(3*z+1)//2
                odds+=1
                b=3*b+(1<<(j-1))
            else:z//=2
            phases[(c,j)]=(odds,b)
    found=[];tested=0
    for word,h,t,b in words(22):
        for c in (1,5,17):
            s0,b0=phases[(c,h)]
            if t==s0:
                tested+=1
                A=3**t
                if b>b0 and (b-b0)%A==0:
                    found.append({"defect":c,"steps":h,"source_word":word,
                                  "difference":(b-b0)//A})
    result={"source_depth":22,"equal_multiplier_cases_checked":tested,
            "uniform_smaller_mergers":found}
    Path(__file__).with_name("equal_multiplier_audit.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))


if __name__=="__main__":main()
