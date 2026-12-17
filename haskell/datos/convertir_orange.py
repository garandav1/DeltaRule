import sys, re, statistics
src, out = sys.argv[1], sys.argv[2]
def san(s): return re.sub(r'[^A-Za-z0-9]+','_',s.strip()).strip('_')
def read(p):
    L=[l.rstrip('\n').split('\t') for l in open(p, encoding='utf-8')]
    return L[0], L[1], L[2], L[3:]
def write(name, attrs, objs):
    seen=[]; [seen.append(a) for a in attrs if a not in seen]
    with open(out+'/'+name+'.ctx','w') as f:
        f.write('\t'.join(seen)+'\n')
        for o,xs in objs: f.write(o+'\t'+','.join(sorted(set(xs)))+'\n')
    print(name, len(objs), 'objects', len(seen), 'attributes')
def nominal(hdr, rows, cols, cont=()):
    attrs=[]; objs=[]
    med={}
    for c in cont:
        i=hdr.index(c); vals=[float(r[i]) for r in rows if r[i] not in ('?','')]
        med[c]=statistics.median(vals)
    for c in cols:
        i=hdr.index(c)
        if c in cont: attrs += [san(c)+'_le_med', san(c)+'_gt_med']
        else:
            for v in sorted({r[i] for r in rows if r[i] not in ('?','')}): attrs.append(san(c)+'='+san(v))
    for k,r in enumerate(rows):
        xs=[]
        for c in cols:
            i=hdr.index(c); v=r[i]
            if v in ('?',''): continue
            if c in cont: xs.append(san(c)+('_le_med' if float(v)<=med[c] else '_gt_med'))
            else: xs.append(san(c)+'='+san(v))
        objs.append(('o%d'%k, xs))
    return attrs, objs
# zoo
h,t,_,R=read(src+'/zoo.tab')
binc=[c for c in h[1:] if c not in ('legs','type')]
attrs=[san(c) for c in binc]; objs=[]
legs=sorted({r[h.index('legs')] for r in R}, key=float); types=sorted({r[-1] for r in R})
attrs+=['legs='+l for l in legs]+['type='+san(x) for x in types]
for r in R:
    xs=[san(c) for c in binc if r[h.index(c)]=='1']+['legs='+r[h.index('legs')],'type='+san(r[-1])]
    objs.append((san(r[0]),xs))
write('zoo',attrs,objs)
for name,f,cont in [('lenses','lenses.tab',()),('titanic','titanic.tab',()),
    ('heart','heart_disease.tab',('age','rest SBP','cholesterol','max HR','ST by exercise','major vessels colored'))]:
    h,t,_,R=read(src+'/'+f)
    a,o=nominal(h,R,h,cont); write(name,a,o)
