module
public import OneLower
public import StoppingBand

@[expose] public section
noncomputable section
namespace DDM.Probes
namespace One
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : Form V} {d e a w : V} {f : Load V} {q z : ℝ}


variable [FiniteDimensional ℝ V]

theorem resolves_center {U : Form V} {b : V} (hb : PD B)
    (ha : B a = f) (hu : U b = f) (hq : 1 ≤ q) (cap : ∀ x, U x x ≤ q^2*B x x) :
    Resolves B U f (blend (rate q) a b) (rate q^2*f (a-b)) := by
  intro G H u v hg hh same eq1 eq2
  let c := blend (rate q) a b
  have legal := hg.legal c
  obtain ⟨s,t,hs,ht,_,hwidth⟩ := after_center hb ha hu hq cap rfl legal
  have hp := hb.increase (((posterior legal).mp (endpoints legal.2.2 (.inl rfl))).1.1)
  have bound1 := compliance_order hp.1 (hg.update c).1 hs eq1
  have hH := (posterior legal).mpr ⟨hh,same.symm⟩
  have bound2 := compliance_order (hb.increase hh.1).1 hH.2 eq2 ht
  rw [map_sub] at hwidth ⊢
  linarith only [bound1,bound2,hwidth]

theorem on_ray (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (ray : ∃ t : ℝ, a = t • w) : Resolves B (q^2 • B) f w (price q f a) := by
  have cap (x : V) : (q^2 • B) x x ≤ q^2 * B x x := le_rfl
  have good := resolves_center hb ha (scaled_solution ha hq) hq.le cap
  have iden : price q f a = rate q^2*f (a-(q^2)⁻¹ • a) := by
    rw [price,spanWidth,map_sub,map_smul,smul_eq_mul]
    ring
  rw [iden]
  obtain ⟨s,hs⟩ := ray
  intro G H u v hg hh same eq1 eq2
  apply good G H u v hg hh _ eq1 eq2
  simp only [blend,hs,map_add,map_smul,same]

theorem lower (dim : 3 ≤ Module.finrank ℝ V)
    (hb : PD B) (ha : B a = f) (hq : 1 < q) {δ : ℝ}
    (ok : Resolves B (q^2 • B) f w δ) :
    price q f a ≤ δ ∧ (δ ≤ price q f a → ∃ t : ℝ, a = t • w) := by
  obtain ⟨hp,hu⟩ := strict_parts hq
  by_cases hw : w = 0
  · subst w
    have k := idle hb ha hq ok
    have pos : 0 ≤ f a := by rw [← ha]; exact hb.1.2 _
    have gap : spanWidth q f a-price q f a = (1-rate q^2)*(1-(q^2)⁻¹)*f a := by
      unfold price spanWidth
      ring
    constructor
    · refine le_trans (b := spanWidth q f a) (sub_nonneg.mp ?_) k
      rw [gap]
      positivity
    intro h
    have h0 : a = 0 := by
      by_contra hn
      have he : 0 < f a := by rw [← ha]; exact hb.2 a hn
      have hp' : 0 < (1-rate q^2)*(1-(q^2)⁻¹)*f a := by positivity
      linarith only [gap,h,k,hp']
    exact ⟨0,by rw [h0,zero_smul]⟩
  obtain ⟨l,d,hw',hd⟩ := unit_factor hb hw
  obtain ⟨e,h,he⟩ := hidden dim hb hd f
  have k := plane_lower h hb ha he hq hw' ok
  have pn := hb.1.2 (a-f d • d)
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hp hu).le pn)).trans k
  intro hδ
  have heq : a = f d • d := by
    by_contra hn
    have p := mul_pos (mul_pos hp hu) (hb.2 _ (sub_ne_zero.mpr hn))
    linarith only [k,hδ,p]
  have hn : l ≠ 0 := fun h0 => hw (by rw [hw',h0,zero_smul])
  exact ⟨f d/l,by rw [hw',smul_smul,div_mul_cancel₀ _ hn,← heq]⟩

/-- Exact deterministic single-query minimax width in dimension at least
three. The zero load and the zero query are included in the quantifiers. -/
theorem one_query (dim : 3 ≤ Module.finrank ℝ V)
    (hb : PD B) (ha : B a = f) (hq : 1 < q) (δ : ℝ) :
    (∃ w, Resolves B (q^2 • B) f w δ) ↔ price q f a ≤ δ := by
  constructor
  · rintro ⟨w,hw⟩
    exact (lower dim hb ha hq hw).1
  intro h
  have p := on_ray hb ha hq (w := a) ⟨1,(one_smul ℝ a).symm⟩
  exact ⟨a,fun G H u v hg hh same eu ev => (p G H u v hg hh same eu ev).trans h⟩

/-- All and only optimal directions. For zero load the right side is automatic. -/
theorem optimal_iff (dim : 3 ≤ Module.finrank ℝ V)
    (hb : PD B) (ha : B a = f) (hq : 1 < q) (w : V) :
    Resolves B (q^2 • B) f w (price q f a) ↔ ∃ t : ℝ, a = t • w :=
  ⟨fun h => (lower dim hb ha hq h).2 le_rfl,on_ray hb ha hq⟩

end One
end DDM.Probes
