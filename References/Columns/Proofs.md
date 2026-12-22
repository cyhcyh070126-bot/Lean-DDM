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
