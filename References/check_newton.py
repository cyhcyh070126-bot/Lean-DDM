"""Replay the nonlinear restriction principle and perturbation estimates."""
from check_models import main

NEWTON = (
    ("RestrictedNewton", "NEWTON", ("newton_steps", "commute"), "RestrictedNewton.iterates"),
    ("NewtonDefect", "DEFECT", ("matching_iff", "point_agreement_insufficient"),
     "NewtonDefect.restricted_residual"),
    ("NewtonBudget", "SWEEP", ("invariant", "sharp"), "NewtonBudget.forcing"),
)


if __name__ == "__main__":
    main(NEWTON, "newton_graph.csv")
