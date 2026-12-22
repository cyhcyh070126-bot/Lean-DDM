"""Replay the RAS factor bounds and the four-site test."""
from check_models import main

PAIR = (
    ("TwoPass", "PAIR", ("radius", "paired"), "TwoPass.eigen_bound"),
    ("PoissonFour", "GRID", ("one_step", "two_steps"), "PoissonFour.exact_radius"),
)


if __name__ == "__main__":
    main(PAIR, "parallel_graph.csv")
