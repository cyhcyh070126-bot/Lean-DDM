"""Optional local wall times for the third suite. Never a CI threshold."""
import csv
import sys
from time import perf_counter_ns
import nonlinear as nl
import numpy as np

def benchmark():
    G,d2,ct,*_ = nl.coordinates()
    c = .45
    models = {}
    rows = []
    for seed in range(625,629):
        start = perf_counter_ns()
        models[seed] = nl.fit(G,d2,c,seed)
        rows.append(["fit_both",str(seed),1,perf_counter_ns()-start])
    tasks = []
    for v in np.random.default_rng(751).normal(size=(8,nl.N)):
        for amp in (.03,.65,3.5):
            f = nl.solve(ct,amp*v/nl.norm(nl.solve(ct,v)))
            for eta in nl.ETAS:
                for seed in models:
                    tasks.append((models[seed],eta,f))
    # Warm all code paths, rotate the policy order in each block and shuffle tasks.
    policies = ("tangent","network","picard2","hybrid","cubic_hybrid")
    for method in policies:
        w,eta,f = tasks[-1]
        nl.trajectory(G,d2,c,w,method,eta,f)
    rng = np.random.default_rng(752)
    for j in range(len(policies)):
        rng.shuffle(tasks)
        for method in policies[j:]+policies[:j]:
            start = perf_counter_ns()
            for w,eta,f in tasks:
                nl.trajectory(G,d2,c,w,method,eta,f)
            rows.append([method,str(j+1),len(tasks),perf_counter_ns()-start])
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(["policy","repetition_or_seed","paths_or_fits","elapsed_ns"])
    writer.writerows(rows)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    benchmark()
