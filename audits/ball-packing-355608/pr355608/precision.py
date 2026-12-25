"""A valid three-ball fixture illustrating the precision docstring discrepancy."""
import importlib.util,pathlib,sys,json
P=pathlib.Path(sys.argv[1])
spec=importlib.util.spec_from_file_location("bp",P/"tools/chemistry/ball_packing.py")
bp=importlib.util.module_from_spec(spec)
spec.loader.exec_module(bp)
rec=json.loads(next(P.glob("tools/chemistry/records/ball-packing*.json")).read_text())
rows=['poly 0 1','interval -1 1','n 3','1 0 0 0 0','-1 1 0 0 1','-1 -1 0 0 1']
original=bp.FastTables.precision
def log(self,cmax):
    K,s=original(self,cmax)
    print('cmax',cmax,'amax',self.amax,'K',K,'shift',s)
    stated=sum(((c>>s)+1)*a*(1<<K) for c,a in zip(cmax,self.amax) if c)
    unshifted=sum(c*a*(1<<K) for c,a in zip(cmax,self.amax) if c)
    print('doc expression',stated,'target',1<<61,'unshifted bound',unshifted)
    assert s==0 and stated>1<<61 and unshifted<=1<<61
    return K,s
bp.FastTables.precision=log
result=bp.check(rec,list(enumerate(rows,1)))
assert result['details']['contacts']==3 and not result['improved']
print('correct contact count',result['details']['contacts'])
