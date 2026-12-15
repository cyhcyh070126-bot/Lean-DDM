module

public import DDM.ClosedSum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
/-! Bauschke, Deutsch and Hundal (2007 preprint), §4, (4.13).
The failed decomposition and the slow convergence theorem are separate claims. -/
open scoped lp
noncomputable section
namespace DDM.Obstruction

abbrev H := ℓ²(ℕ, ℝ)
def u : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)
def p (n : ℕ) := ((n:ℝ)+1) • u (2*n+2) + u (2*n+1)
def q (n : ℕ) := ((n:ℝ)+1) • u (2*n+2) + u (2*n+3)
def even (g : ℕ → H) (j : ℕ) := g (2*j+1)
def hull (g : ℕ → H) := (Submodule.span ℝ (Set.range g))ᗮᗮ

theorem generator (g : ℕ → H) (n : ℕ) : g n ∈ hull g :=
  Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (Set.mem_range_self n))

theorem test (g : ℕ → H) (y : H) (h : ∀ n, inner ℝ (g n) y = 0) :
    y ∈ (hull g)ᗮ := by
  have sub : Submodule.span ℝ (Set.range g) ≤ (Submodule.span ℝ ({y} : Set H))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h n)
  have hy : y ∈ (Submodule.span ℝ (Set.range g))ᗮ :=
    fun _ hx => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub hx)
  exact Submodule.le_orthogonal_orthogonal _ hy

theorem recurrence (n : ℕ) {x : H} (hx : x ∈ hull p ⊓ hull q) :
    inner ℝ (u (2*n+2)) x = (n+1:ℝ) * inner ℝ (u (2*n+1)) x ∧
    inner ℝ (u (2*n+2)) x = (n+1:ℝ) * inner ℝ (u (2*n+3)) x := by
  have h (g : ℕ → H) (hg : x ∈ hull g) (k : ℕ)
      (ht : ∀ j, inner ℝ (g j) (u (2*n+2) - (n+1:ℝ) • u k) = 0) :
      inner ℝ (u (2*n+2)) x = (n+1:ℝ) * inner ℝ (u k) x := by
    have e := (Submodule.mem_orthogonal' _ _).mp (test g _ ht) _ hg
    rwa [inner_sub_left,real_inner_smul_left,sub_eq_zero] at e
  constructor
  · apply h p hx.1
    intro j
    simp only [p,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal]
    by_cases he : j=n
    · subst j; split_ifs <;> first | omega | ring
    · split_ifs <;> first | omega | ring
  · apply h q hx.2
    intro j
    simp only [q,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal]
    by_cases he : j=n
    · subst j; split_ifs <;> first | omega | ring
    · split_ifs <;> first | omega | ring

theorem disjoint : hull p ⊓ hull q = ⊥ := by
  apply bot_unique
  intro x hx
  have base (i : ℕ) (hi : i ≤ 1) : inner ℝ (u i) x = 0 := by
    have hy : u i ∈ (hull q)ᗮ := by
      apply test
      intro j
      simp only [q,inner_add_left,real_inner_smul_left,orthonormal_iff_ite.mp u.orthonormal,
        ite_eq_right (show 2*j+2 ≠ i by omega),ite_eq_right (show 2*j+3 ≠ i by omega),mul_zero,add_zero]
    exact (Submodule.mem_orthogonal' _ _).mp hy _ hx.2
  have all (i : ℕ) : inner ℝ (u i) x = 0 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi : i ≤ 1
      · exact base i hi
      let n := (i-2)/2
      have e := recurrence n hx
      have hz := (e.1.trans (by rw [ih (2*n+1) (by omega),mul_zero]) :
        inner ℝ (u (2*n+2)) x = 0)
      rcases show i = 2*n+2 ∨ i = 2*n+3 by omega with he|he
      · rw [he]; exact hz
      · rw [he]
        exact (mul_eq_zero.mp (e.2.symm.trans hz)).resolve_left (by positivity)
  change x = 0
  apply u.repr.injective
  ext i
  rw [u.repr_apply_apply,all,map_zero]
  rfl

theorem nonclosed : ¬ IsClosed (↑(hull p ⊔ hull q) : Set H) := by
  intro h
  let : (hull p).HasOrthogonalProjection := by unfold hull; infer_instance
  let : (hull q).HasOrthogonalProjection := by unfold hull; infer_instance
  obtain ⟨C,hc,hs⟩ := DDM.ClosedSum.lift (hull p) (hull q) h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C)
  have ht : p n - q n ∈ hull p ⊔ hull q :=
    Submodule.mem_sup.mpr ⟨_,generator p n,_,(hull q).neg_mem (generator q n),by rw [sub_eq_add_neg]⟩
  obtain ⟨v,hv,w,hw,he,hb⟩ := hs _ ht
  have hz : v - p n ∈ hull p ⊓ hull q := by
    refine ⟨(hull p).sub_mem hv (generator _ _),?_⟩
    rw [show v - p n = - q n - w by
      calc
        _ = (v+w)-p n-w := by abel
        _ = _ := by rw [he]; abel]
    exact (hull q).sub_mem ((hull q).neg_mem (generator _ _)) hw
  rw [disjoint] at hz
  have ve : v = p n := sub_eq_zero.mp hz
  have hsmall : ‖p n - q n‖ ≤ 2 := by
    rw [p,q,add_sub_add_left_eq_sub]
    simpa only [u.orthonormal.1,show (1:ℝ)+1=2 by norm_num] using
      norm_sub_le (u (2*n+1)) (u (2*n+3))
  have hlarge := real_inner_le_norm (u (2*n+2)) (p n)
  have hp : inner ℝ (u (2*n+2)) (p n) = (n:ℝ)+1 := by
    rw [p,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,u.orthonormal.1,
        orthonormal_iff_ite.mp u.orthonormal,ite_eq_right (by omega : 2*n+2 ≠ 2*n+1)]
    ring
  rw [hp,u.orthonormal.1,one_mul] at hlarge
  rw [ve] at hb
  have hm := (max_le_iff.mp hb).1.trans (mul_le_mul_of_nonneg_left hsmall hc.le)
  linarith only [hm,hn,hlarge]

theorem witness : p 2 ∈ hull p ∧ p 2 ∈ (hull (even p))ᗮ ∧
    inner ℝ (q 1) (p 2) = 1 := by
  refine ⟨generator _ _,test _ _ ?_,?_⟩
  · intro j
    simp only [even,p,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal]
    split_ifs <;> first | omega | ring
  · norm_num [q,p,u.orthonormal.1,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp u.orthonormal]

theorem failed_split :
    hull p ≠ hull (even p) ⊔ (hull p ⊓ (hull (even p))ᗮ ⊓ (hull (even q))ᗮ) := by
  intro he
  obtain ⟨hx,horth,hq⟩ := witness
  rw [he] at hx
  obtain ⟨e,he',v,hv,hs⟩ := Submodule.mem_sup.mp hx
  have ho : e ∈ (hull (even p))ᗮ := by
    rw [← hs] at horth
    simpa only [add_sub_cancel_right] using (hull (even p))ᗮ.sub_mem horth hv.1.2
  have ez : e = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho e he')
  rw [ez,zero_add] at hs
  have hc : inner ℝ (q 1) v = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv.2 _ (generator (even q) 0)
  rw [hs,hq] at hc
  exact one_ne_zero hc

theorem step_three :
    hull p ⊓ hull q = ⊥ ∧ ¬ IsClosed (↑(hull p ⊔ hull q) : Set H) ∧
    hull p ≠ (hull p ⊓ hull q) ⊔ hull (even p) ⊔
      (hull p ⊓ (hull (even p))ᗮ ⊓ (hull (even q))ᗮ) := by
  refine ⟨disjoint,nonclosed,?_⟩
  rw [disjoint,bot_sup_eq]
  exact failed_split

end DDM.Obstruction
