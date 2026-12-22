"""Recheck weighted row arguments, patch solves, sweep convergence and the endpoint."""
from check_models import main

COVER = (
    ("WeightedRows", "ROWS", ("scaling", "row"), "WeightedRows.split"),
    ("SchwarzPatch", "LOCAL", ("shrink", "exact_patch"), "SchwarzPatch.estimate"),
    ("WeightedSweep", "SWEEPS", ("multiplicative", "additive"), "WeightedSweep.visits"),
    ("SchwarzRate", "MWEIGHT", ("parallel_limit", "successive_limit"), "SchwarzRate.limit"),
    ("HSchwarz", "PATCHES", ("full", "translation"), "WeightedRows.scaling"),
    ("SchwarzEndpoint", "BORDER", ("sharp", "obstruction"), "SchwarzEndpoint.obstruction"),
)


if __name__ == "__main__":
    main(COVER, "weighted_graph.csv")
