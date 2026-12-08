#!/usr/bin/env python3
"""Verify the new cutoff/source task and preserve its published parent."""
from pathlib import Path
from hashlib import sha256
import json,re,subprocess,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT='d47c63095e608ea2668aef52ec867f17a90574c1'
REPORT_BASE='6dd2c79f97bd6cc985b8e41a6120b04640120529'
PARENT_DIR='research_directions/source-bit-forcing-2026-12-08'

def digest(path):return sha256(path.read_bytes()).hexdigest()
def bind(record):
    for name,expected in record['sha256'].items():assert digest(ROOT/name)==expected,name
    return len(record['sha256'])
def replay(driver,receipt):
    before=receipt.read_bytes()
    run=subprocess.run([sys.executable,str(driver)],cwd=ROOT,capture_output=True,text=True)
    assert run.returncode==0,(driver.name,run.stdout,run.stderr)
    assert before==receipt.read_bytes(),('receipt changed by rerun',receipt.name)
    return json.loads(before)
def main():
    sys.path.insert(0,str(ROOT/'tools'))
    from repository_paths import RepositoryPaths
    paths=RepositoryPaths(ROOT)
    old=json.loads(subprocess.check_output(['git','show',REPORT_BASE+':research_report/source_manifest.json'],cwd=ROOT))
    assert len(old['sources_sha256'])==900
    for relative,expected in old['sources_sha256'].items():paths.check_sha256(relative,expected)
    names=subprocess.check_output(['git','ls-tree','-r','--name-only',PARENT,PARENT_DIR],cwd=ROOT,text=True).splitlines()
    assert len(names)==26
    for name in names:
        assert (ROOT/name).read_bytes()==subprocess.check_output(['git','show',PARENT+':'+name],cwd=ROOT),name
    suites={}
    for label,driver,receipt,total in (
        ('cutoff','verify_general_cutoff.py','cutoff_validation.json',36873),
        ('arithmetic','arithmetic/verify_source_task.py','arithmetic/validation.json',5969),
    ):
        record=replay(HERE/driver,HERE/receipt)
        assert record['status']=='passed' and record['assertions']==sum(record['categories'].values())==total
        bind(record)
        suites[label]={'driver':str((HERE/driver).relative_to(ROOT)),
            'receipt':str((HERE/receipt).relative_to(ROOT)),
            'receipt_sha256':digest(HERE/receipt),'assertions':total,
            'categories':record['categories'],'receipt_unchanged_by_rerun':True}
    reviews={}
    for label,driver,controls,review,total in (
        ('cutoff','verify_cutoff_review.py','controls.json','strategy_review.json',12037),
        ('arithmetic','verify_arithmetic_review.py','arithmetic_controls.json','arithmetic_review.json',5356),
    ):
        control=replay(HERE/'review'/driver,HERE/'review'/controls)
        assert control['status']=='passed' and control['assertions']==sum(control['categories'].values())==total
        record=json.loads((HERE/'review'/review).read_text())
        assert record['status']=='accepted_with_stated_hypotheses'
        assert record['independent_assertions']==total
        reviews[label]={'receipt':str((HERE/'review'/review).relative_to(ROOT)),
            'receipt_sha256':digest(HERE/'review'/review),
            'bound_input_count':bind(record),'separate_review_controls':total}
    links=0
    for path in HERE.rglob('*.md'):
        content=re.sub(r'(```|~~~).*?\1','',path.read_text(),flags=re.S)
        for link in re.findall(r'\[[^]]*\]\(([^)]+)\)',content):
            if re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:',link) or link.startswith('#'):continue
            dest=path.parent.joinpath(link.split('#',1)[0]).resolve()
            assert dest==HERE/'validation.json' or dest.exists(),(path.name,link)
            links+=1
    artifacts=sorted(p for p in HERE.rglob('*') if p.is_file()
                     and p.suffix in ('.md','.py','.tex','.json') and p!=HERE/'validation.json')
    result={'schema_version':1,'status':'passed','date':'2026-12-08',
        'parent_research_snapshot':PARENT,'branch_base':PARENT,'parent_pr':36,
        'prior_report_integration':REPORT_BASE,'component':str(HERE.relative_to(ROOT)),
        'finite_assertions':{k:v['assertions'] for k,v in suites.items()},
        'total_finite_assertions':42842,'separate_independent_review_controls':17393,
        'suites':suites,'reviews':reviews,'prior_frozen_source_hashes_verified':900,
        'frozen_parent_component_sha256':{n:digest(ROOT/n) for n in names},
        'local_markdown_links_checked':links,
        'sha256':{str(p.relative_to(ROOT)):digest(p) for p in artifacts},
        'scope':{
            'uniform_ordinary_proofs_separate_from_finite_controls':True,
            'general_cutoff_first_block_maximum_proved':True,
            'common_phase_compensation_proved':True,
            'conditional_depth_nine_contradiction_proved':True,
            'cutoff_nine_inverse_and_precision_specialization_proved':True,
            'suffix_extrema_attributed_to_inherited_results':True,
            'formal_endpoint_interval_only_necessary':True,
            'completed_charge_carry_lower_bound_proved':True,
            'direct_late_target_reduced_height_lower_bound_proved':True,
            'source_weight_or_count_upper_bound_proved':False,
            'general_source_high_bit_forcing_proved':False,
            'unrestricted_endpoint_exclusion_proved':False,
            'universal_coverage_proved':False,'collatz_conjecture_proved':False,
            'nonbase_full_source_materialized':False,'historical_suites_replayed':False,
            'parent_research_suites_replayed':False,'lean_replayed':False,
            'external_peer_review_claimed':False,'duplicate_reruns_counted_again':False,
            'new_pdf_compiled_by_this_mathematical_component':False,
        }}
    assert sum(result['finite_assertions'].values())==result['total_finite_assertions']
    assert sum(v['separate_review_controls'] for v in reviews.values())==result['separate_independent_review_controls']
    (HERE/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'passed','finite_assertions':result['finite_assertions'],
        'total_finite_assertions':42842,'separate_review_controls':17393,
        'review_bindings':sum(v['bound_input_count'] for v in reviews.values()),
        'prior_report_sources':900,'frozen_parent_files':26},indent=2))
if __name__=='__main__':main()
