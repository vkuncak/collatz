#!/usr/bin/env python3
"""Verify current cofactor research and preserve all published source inputs."""
from pathlib import Path
from hashlib import sha256
import json,re,subprocess,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENT='6146085ec1b70d95f1de7d68700fbf9e4b517b67'
PARENT_MATH='77de963bcc4f64dda544eea515426620cfcf52a3'
PARENT_DIR='research_directions/entry-cutoff-envelope-2026-12-08'

def digest(path):return sha256(path.read_bytes()).hexdigest()
def bind(record):
    for name,expected in record['sha256'].items():assert digest(ROOT/name)==expected,name
    return len(record['sha256'])
def replay(driver,receipt):
    before=receipt.read_bytes()
    run=subprocess.run([sys.executable,str(driver)],cwd=ROOT,capture_output=True,text=True)
    assert run.returncode==0,(driver.name,run.stdout,run.stderr)
    assert before==receipt.read_bytes(),('receipt changed by rerun',receipt.name)
    record=json.loads(before)
    assert record['status']=='passed'
    assert record['assertions']==sum(record['categories'].values())
    return record

def main():
    sys.path.insert(0,str(ROOT/'tools'))
    from repository_paths import RepositoryPaths
    paths=RepositoryPaths(ROOT)
    old=json.loads(subprocess.check_output(
        ['git','show',PARENT+':research_report/source_manifest.json'],cwd=ROOT))
    assert len(old['sources_sha256'])==948
    for relative,expected in old['sources_sha256'].items():paths.check_sha256(relative,expected)
    names=subprocess.check_output(
        ['git','ls-tree','-r','--name-only',PARENT_MATH,PARENT_DIR],cwd=ROOT,text=True).splitlines()
    assert len(names)==22
    for name in names:
        assert (ROOT/name).read_bytes()==subprocess.check_output(
            ['git','show',PARENT_MATH+':'+name],cwd=ROOT),name
    suites={}
    for label,driver,receipt in (
        ('dynamics','dynamics/verify_normalized_cofactor.py','dynamics/validation.json'),
        ('elimination','arithmetic/verify_elimination.py','arithmetic/validation.json'),
        ('certificate','arithmetic/verify_small_combination.py','arithmetic/small_combination_validation.json'),
        ('bounded_odd_gcd','strategy/verify_bounded_odd_gcd.py','strategy/validation.json'),
    ):
        record=replay(HERE/driver,HERE/receipt);bind(record)
        suites[label]={'driver':str((HERE/driver).relative_to(ROOT)),
            'receipt':str((HERE/receipt).relative_to(ROOT)),
            'receipt_sha256':digest(HERE/receipt),
            'assertions':record['assertions'],'categories':record['categories'],
            'receipt_unchanged_by_rerun':True}
    assert suites['dynamics']['assertions']==15345
    assert suites['elimination']['assertions']==10025
    assert suites['certificate']['assertions']==5936
    reviews={}
    for label,driver,controls,receipt in (
        ('cofactor_and_certificate','verify_cofactor_review.py','controls.json','review.json'),
        ('bounded_odd_gcd','verify_strategy_review.py','strategy_controls.json','strategy_review.json'),
    ):
        control=replay(HERE/'review'/driver,HERE/'review'/controls)
        record=json.loads((HERE/'review'/receipt).read_text())
        assert record['status']=='accepted_with_stated_hypotheses'
        assert record['independent_assertions']==control['assertions']
        reviews[label]={'receipt':str((HERE/'review'/receipt).relative_to(ROOT)),
            'receipt_sha256':digest(HERE/'review'/receipt),
            'bound_input_count':bind(record),'separate_review_controls':control['assertions']}
    primary_path=HERE/'review/yu_primary_check.json'
    primary=json.loads(primary_path.read_text())
    assert primary['status']=='accepted_with_explicit_hypotheses'
    assert primary['external_source']['printed_pages']==[241,242]
    assert primary['checked_specialization']['K0']==836018346416000
    primary_review={'receipt':str(primary_path.relative_to(ROOT)),
        'receipt_sha256':digest(primary_path),'bound_input_count':bind(primary),
        'printed_pages_actually_inspected':[241,242],
        'external_pdf_sha256':primary['external_source']['pdf_sha256'],
        'kind':'Focused direct inspection of the inherited introductory theorem and current substitutions; not a full-paper proof audit or external peer review.'}
    links=0
    for path in HERE.rglob('*.md'):
        content=re.sub(r'(\x60{3}|~~~).*?\1','',path.read_text(),flags=re.S)
        for link in re.findall(r'\[[^]]*\]\(([^)]+)\)',content):
            if re.match(r'^[a-zA-Z][a-zA-Z0-9+.-]*:',link) or link.startswith('#'):continue
            dest=path.parent.joinpath(link.split('#',1)[0]).resolve()
            assert dest==HERE/'validation.json' or dest.exists(),(path.name,link)
            links+=1
    artifacts=sorted(p for p in HERE.rglob('*') if p.is_file()
        and p.suffix in ('.md','.py','.tex','.json') and p!=HERE/'validation.json')
    result={'schema_version':1,'status':'passed','date':'2026-12-08',
        'branch':'research/source-cofactor-relations-2026-12-08','branch_base':PARENT,
        'parent_pr':37,'parent_research_snapshot':PARENT_MATH,
        'prior_report_integration':PARENT,'component':str(HERE.relative_to(ROOT)),
        'finite_assertions':{k:v['assertions'] for k,v in suites.items()},
        'total_finite_assertions':sum(v['assertions'] for v in suites.values()),
        'separate_independent_review_controls':sum(v['separate_review_controls'] for v in reviews.values()),
        'suites':suites,'reviews':reviews,'primary_source_review':primary_review,
        'prior_frozen_source_hashes_verified':948,
        'frozen_parent_component_sha256':{n:digest(ROOT/n) for n in names},
        'local_markdown_links_checked':links,
        'sha256':{str(p.relative_to(ROOT)):digest(p) for p in artifacts},
        'scope':{
            'uniform_ordinary_proofs_separate_from_finite_controls':True,
            'exact_shifted_cofactor_transport_proved':True,
            'first_departure_precision_and_neutral_case_proved':True,
            'guarded_neutral_residence_bounds_proved':True,
            'normalized_ratio_reduced_height_dichotomy_proved':True,
            'scoped_linear_and_rational_state_elimination_proved':True,
            'surviving_integer_combination_lattice_proved':True,
            'bounded_nonneutral_endpoint_and_odd_divisor_proved':True,
            'all_prefix_guarded_window_lattice_stabilization_proved':True,
            'sufficient_small_combination_rejection_certificate_proved':True,
            'exact_zero_case_explicitly_handled':True,
            'fresh_primary_Yu_intro_pages_inspected':True,
            'full_Yu_paper_proof_audited':False,'new_deep_external_theorem_imported':False,
            'source_weight_or_count_upper_bound_proved':False,
            'heavy_charge_forces_small_combination_proved':False,
            'general_source_high_bit_forcing_proved':False,
            'unrestricted_endpoint_exclusion_proved':False,
            'universal_coverage_proved':False,'collatz_conjecture_proved':False,
            'nonbase_full_source_materialized':False,'historical_suites_replayed':False,
            'parent_research_suites_replayed':False,'lean_replayed':False,
            'external_peer_review_claimed':False,'duplicate_reruns_counted_again':False,
            'new_pdf_compiled_by_this_mathematical_component':False}}
    (HERE/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'passed','finite_assertions':result['finite_assertions'],
        'total_finite_assertions':result['total_finite_assertions'],
        'separate_review_controls':result['separate_independent_review_controls'],
        'review_bindings':sum(v['bound_input_count'] for v in reviews.values()),
        'primary_review_bindings':primary_review['bound_input_count'],
        'prior_report_sources':948,'frozen_parent_files':len(names),
        'component_files_including_receipt':len(artifacts)+1},indent=2))
if __name__=='__main__':main()
