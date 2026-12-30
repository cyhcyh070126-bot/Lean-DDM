"""Replay virtual work, finite element assembly and the two-strip test."""
from check_models import main

MECHANICS = (
    ("Elasticity", "MECHELASTICITY", ("discrete_condensation", "nonmatching_dn"), "DDM.Schur.condensation"),
    ("Antiplane", "MECHANTIPLANE", ("weak_form", "mixed_boundary"), "Antiplane.stress_work"),
    ("ConsistentLoad", "MECHCONSISTENTLOAD", ("edge", "body"), "ConsistentLoad.quadratic"),
    ("Triangle", "MECHTRIANGLE", ("internal_force", "floating"), "Triangle.element_work"),
    ("LegMesh", "MECHLEGMESH", ("positive_iff", "lifting"), "LegMesh.free_iff"),
    ("RigidPatch", "MECHRIGIDPATCH", ("supported", "constrained"), "RigidPatch.rigid"),
    ("Triangulation", "MECHTRIANGULATION", ("grounded", "assembly"), "Triangulation.metric_pos"),
    ("Strip", "MECHSTRIP", ("positive", "equilibrium"), "Triangulation.grounded"),
    ("StripModes", "MECHSTRIPMODES", ("physical", "spectrum"), "StripModes.pair"),
    ("ModeRange", "MECHMODERANGE", ("two_strips", "modal_work"), "StripModes.physical"),
    ("StripTest", "MECHSTRIPTEST", ("interval", "half_step"), "ModeRange.two_strips"),
    ("AxialShear", "MECHAXIALSHEAR", ("equilibrium", "stress"), "Antiplane.weak_form"),
    ("ReducedWork", "MECHREDUCEDWORK", ("increment", "derivative"), "Elasticity.trace_variation"),
    ("Receiver", "MECHRECEIVER", ("switch", "choices"), "Receiver.positive_ratio"),
    ("LayerOrder", "MECHLAYERORDER", ("role_effect", "switch_test"), "Receiver.half_iff"),
    ("GlobalStrip", "MECHGLOBALSTRIP", ("assembled", "exact_field"), "GlobalStrip.fixed_work"),
)


if __name__ == "__main__":
    main(MECHANICS, "elasticity_graph.csv")
