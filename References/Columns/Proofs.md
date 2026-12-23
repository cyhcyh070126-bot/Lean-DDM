# Direct proof references for the column cut

Each row links to its Lean statement. Inputs are direct uses of other named theorems in the same file, extracted from proof terms. The [declaration table](column_graph.csv) also lists type references, definitions and imported names.

| Lean theorem | Direct inputs |
|---|---|
| [`admissible`](ColumnCut.lean#L35) | — |
| [`transfer`](ColumnCut.lean#L42) | — |
| [`peak_le`](ColumnCut.lean#L79) | — |
| [`minimizes`](ColumnCut.lean#L84) | [`admissible`](ColumnCut.lean#L35) · [`transfer`](ColumnCut.lean#L42) · [`peak_le`](ColumnCut.lean#L79) |
| [`all_cuts`](ColumnCut.lean#L91) | [`peak_le`](ColumnCut.lean#L79) · [`minimizes`](ColumnCut.lean#L84) |
| [`two_sweeps`](ColumnCut.lean#L126) | — |
| [`box_bound`](ColumnCut.lean#L146) | [`peak_le`](ColumnCut.lean#L79) · [`two_sweeps`](ColumnCut.lean#L126) |
| [`attained`](ColumnCut.lean#L177) | [`two_sweeps`](ColumnCut.lean#L126) · [`box_bound`](ColumnCut.lean#L146) |
| [`optimal_box`](ColumnCut.lean#L207) | [`admissible`](ColumnCut.lean#L35) · [`minimizes`](ColumnCut.lean#L84) · [`box_bound`](ColumnCut.lean#L146) |
| [`compare`](ColumnCut.lean#L238) | — |
| [`unique`](ColumnCut.lean#L269) | [`compare`](ColumnCut.lean#L238) |
| [`solve_mono`](ColumnCut.lean#L275) | [`compare`](ColumnCut.lean#L238) |
| [`solve_uses`](ColumnCut.lean#L282) | [`unique`](ColumnCut.lean#L269) |
| [`cubic_mono`](ColumnCut.lean#L290) | — |
| [`load_properties`](ColumnCut.lean#L302) | — |
| [`off_site`](ColumnCut.lean#L320) | — |
| [`regular`](ColumnCut.lean#L328) | — |
| [`between`](ColumnCut.lean#L335) | [`compare`](ColumnCut.lean#L238) · [`unique`](ColumnCut.lean#L269) · [`off_site`](ColumnCut.lean#L320) · [`regular`](ColumnCut.lean#L328) |
| [`homogeneous`](ColumnCut.lean#L386) | [`peak_le`](ColumnCut.lean#L79) · [`between`](ColumnCut.lean#L335) |
| [`rectangle`](ColumnCut.lean#L421) | [`optimal_box`](ColumnCut.lean#L207) · [`solve_mono`](ColumnCut.lean#L275) · [`solve_uses`](ColumnCut.lean#L282) |
| [`grounded_cut`](ColumnCut.lean#L443) | [`attained`](ColumnCut.lean#L177) · [`solve_mono`](ColumnCut.lean#L275) · [`solve_uses`](ColumnCut.lean#L282) · [`load_properties`](ColumnCut.lean#L302) · [`homogeneous`](ColumnCut.lean#L386) · [`rectangle`](ColumnCut.lean#L421) |
| [`enclose`](ColumnCut.lean#L462) | [`compare`](ColumnCut.lean#L238) |
| [`signed_failure`](ColumnCut.lean#L475) | — |
| [`site_bound`](ColumnCut.lean#L489) | — |
| [`arbitrary_bound`](ColumnCut.lean#L500) | [`peak_le`](ColumnCut.lean#L79) · [`two_sweeps`](ColumnCut.lean#L126) · [`site_bound`](ColumnCut.lean#L489) |
| [`arbitrary_cut`](ColumnCut.lean#L532) | [`admissible`](ColumnCut.lean#L35) · [`minimizes`](ColumnCut.lean#L84) · [`arbitrary_bound`](ColumnCut.lean#L500) |
| [`staircase`](ColumnCut.lean#L555) | [`admissible`](ColumnCut.lean#L35) · [`transfer`](ColumnCut.lean#L42) · [`peak_le`](ColumnCut.lean#L79) |
| [`Chain.sorted`](ColumnCut.lean#L578) | — |
| [`Chain.affine`](ColumnCut.lean#L585) | — |
| [`Chain.realizes`](ColumnCut.lean#L594) | — |
| [`Chain.extension`](ColumnCut.lean#L601) | — |
| [`Chain.twice`](ColumnCut.lean#L629) | — |
| [`Chain.constants`](ColumnCut.lean#L637) | — |
| [`Chain.sharp`](ColumnCut.lean#L650) | [`Chain.sorted`](ColumnCut.lean#L578) · [`Chain.twice`](ColumnCut.lean#L629) · [`Chain.constants`](ColumnCut.lean#L637) |
| [`Chain.location`](ColumnCut.lean#L686) | [`Chain.constants`](ColumnCut.lean#L637) |
| [`Chain.bracket`](ColumnCut.lean#L697) | [`Chain.sorted`](ColumnCut.lean#L578) · [`Chain.location`](ColumnCut.lean#L686) |
| [`Chain.crossing_iff`](ColumnCut.lean#L714) | [`Chain.sorted`](ColumnCut.lean#L578) · [`Chain.constants`](ColumnCut.lean#L637) · [`Chain.location`](ColumnCut.lean#L686) |
| [`Chain.optimal`](ColumnCut.lean#L775) | [`Chain.sharp`](ColumnCut.lean#L650) · [`Chain.bracket`](ColumnCut.lean#L697) · [`Chain.crossing_iff`](ColumnCut.lean#L714) |
| [`envelope_le`](ColumnCut.lean#L805) | — |
| [`forced_reach`](ColumnCut.lean#L811) | [`envelope_le`](ColumnCut.lean#L805) |
| [`envelope_triangle`](ColumnCut.lean#L816) | [`envelope_le`](ColumnCut.lean#L805) · [`forced_reach`](ColumnCut.lean#L811) |
| [`least_envelope`](ColumnCut.lean#L827) | [`peak_le`](ColumnCut.lean#L79) · [`envelope_le`](ColumnCut.lean#L805) |
| [`obstruction_lower`](ColumnCut.lean#L848) | [`peak_le`](ColumnCut.lean#L79) |
| [`obstruction_test`](ColumnCut.lean#L880) | [`peak_le`](ColumnCut.lean#L79) · [`envelope_le`](ColumnCut.lean#L805) · [`forced_reach`](ColumnCut.lean#L811) · [`envelope_triangle`](ColumnCut.lean#L816) |
| [`corridor_optimal`](ColumnCut.lean#L921) | [`least_envelope`](ColumnCut.lean#L827) · [`obstruction_lower`](ColumnCut.lean#L848) · [`obstruction_test`](ColumnCut.lean#L880) |
| [`drift_diagonal`](ColumnCut.lean#L942) | — |
| [`drift_triangle`](ColumnCut.lean#L945) | — |
| [`alternating_fields`](ColumnCut.lean#L965) | — |
| [`response_order`](ColumnCut.lean#L986) | — |
| [`corner_greatest`](ColumnCut.lean#L993) | — |
| [`terminal_iff`](ColumnCut.lean#L1015) | [`peak_le`](ColumnCut.lean#L79) · [`site_bound`](ColumnCut.lean#L489) · [`alternating_fields`](ColumnCut.lean#L965) |
| [`optimal_schedule`](ColumnCut.lean#L1047) | [`corridor_optimal`](ColumnCut.lean#L921) · [`terminal_iff`](ColumnCut.lean#L1015) |
| [`adjacent_drift`](ColumnCut.lean#L1076) | — |
| [`radius_at_corner`](ColumnCut.lean#L1093) | [`corner_greatest`](ColumnCut.lean#L993) |
| [`attained_schedule`](ColumnCut.lean#L1099) | [`corridor_optimal`](ColumnCut.lean#L921) · [`alternating_fields`](ColumnCut.lean#L965) · [`response_order`](ColumnCut.lean#L986) · [`corner_greatest`](ColumnCut.lean#L993) · [`optimal_schedule`](ColumnCut.lean#L1047) · [`radius_at_corner`](ColumnCut.lean#L1093) |
| [`retained_perturbation`](ColumnCut.lean#L1136) | [`peak_le`](ColumnCut.lean#L79) |
| [`inexact_cut`](ColumnCut.lean#L1148) | [`obstruction_lower`](ColumnCut.lean#L848) · [`corridor_optimal`](ColumnCut.lean#L921) · [`retained_perturbation`](ColumnCut.lean#L1136) |
| [`feasible_iff`](ColumnCut.lean#L1170) | [`obstruction_lower`](ColumnCut.lean#L848) · [`obstruction_test`](ColumnCut.lean#L880) |
| [`relax_budget`](ColumnCut.lean#L1179) | [`obstruction_lower`](ColumnCut.lean#L848) · [`corridor_optimal`](ColumnCut.lean#L921) |
| [`two_unit_loss`](ColumnCut.lean#L1189) | — |
| [`depth_step`](ColumnCut.lean#L1219) | — |
| [`depth_bound`](ColumnCut.lean#L1230) | — |
| [`rank_iff`](ColumnCut.lean#L1248) | [`depth_step`](ColumnCut.lean#L1219) · [`depth_bound`](ColumnCut.lean#L1230) |
| [`least_rank`](ColumnCut.lean#L1255) | [`depth_bound`](ColumnCut.lean#L1230) |
| [`linear_compare`](ColumnCut.lean#L1279) | [`compare`](ColumnCut.lean#L238) |
| [`pinned_injective`](ColumnCut.lean#L1286) | [`linear_compare`](ColumnCut.lean#L1279) |
| [`positive_rhs_reaches`](ColumnCut.lean#L1292) | — |
| [`pinned_iff`](ColumnCut.lean#L1315) | [`pinned_injective`](ColumnCut.lean#L1286) · [`positive_rhs_reaches`](ColumnCut.lean#L1292) |
| [`comparison_iff`](ColumnCut.lean#L1325) | [`linear_compare`](ColumnCut.lean#L1279) · [`pinned_iff`](ColumnCut.lean#L1315) |
| [`patch_response`](ColumnCut.lean#L1356) | [`solve_mono`](ColumnCut.lean#L275) · [`solve_uses`](ColumnCut.lean#L282) · [`load_properties`](ColumnCut.lean#L302) · [`homogeneous`](ColumnCut.lean#L386) |
| [`patch_schedule`](ColumnCut.lean#L1364) | [`attained_schedule`](ColumnCut.lean#L1099) · [`patch_response`](ColumnCut.lean#L1356) |
