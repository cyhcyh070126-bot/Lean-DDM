module

public import DDM.Slow
public import DDM.ClosedSum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section
/-! A concrete pair with dense proper sum in square-summable sequences. -/
open Filter Topology DDM.XZ DDM.Many
open scoped lp
noncomputable section
namespace DDM.Planes

abbrev H := ℓ²(ℕ × Bool, ℝ)
def b : HilbertBasis (ℕ × Bool) ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ H)

def normal (i : Bool) (n : ℕ) : H :=
  if i then b (n,false) - (n:ℝ) • b (n,true) else b (n,true)

def space (i : Bool) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range (normal i)))ᗮ

instance projectable (i : Bool) : (space i).HasOrthogonalProjection := by
  unfold space
  infer_instance

theorem member (i : Bool) (x : H) :
    x ∈ space i ↔ ∀ n, inner ℝ (normal i n) x = 0 := by
  constructor
  · intro hx n
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (Set.mem_range_self n))
  · intro h
    have sub : Submodule.span ℝ (Set.range (normal i)) ≤
        (Submodule.span ℝ ({x} : Set H))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨n,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h n)
    intro y hy
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub hy)

theorem horizontal (n : ℕ) : b (n,false) ∈ space false := by
  rw [member]
  intro j
  simp [normal,orthonormal_iff_ite.mp b.orthonormal]

theorem tilted (n : ℕ) :
    (n:ℝ) • b (n,false) + b (n,true) ∈ space true := by
  rw [member]
  intro j
  simp [normal,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h
  · rw [h]; ring
  · ring

theorem dense : (space false ⊔ space true).topologicalClosure = ⊤ := by
  have h : Submodule.span ℝ (Set.range b) ≤ space false ⊔ space true := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i⟩,rfl⟩
    cases i with
    | false => exact (le_sup_left : space false ≤ space false ⊔ space true) (horizontal n)
    | true =>
      exact Submodule.mem_sup.mpr ⟨_,(space false).neg_mem
        ((space false).smul_mem (n:ℝ) (horizontal n)),_,tilted n,by abel⟩
  exact top_unique (b.dense_span.ge.trans (Submodule.topologicalClosure_mono h))

theorem forced (n : ℕ) {u v : H} (hu : u ∈ space false) (hv : v ∈ space true)
    (he : u+v = b (n,true)) : (n:ℝ) ≤ ‖v‖ := by
  have h0 : inner ℝ (b (n,true)) u = 0 := (member _ _).mp hu n
  have h1 := congrArg (fun w : H => inner ℝ (b (n,true)) w) he
  simp only [inner_add_right,h0,zero_add,real_inner_self_eq_norm_sq,b.orthonormal.1,one_pow] at h1
  have h2 : inner ℝ (b (n,false) - (n:ℝ) • b (n,true)) v = 0 := (member _ _).mp hv n
  rw [inner_sub_left, real_inner_smul_left,h1,mul_one,sub_eq_zero] at h2
  have c := real_inner_le_norm (b (n,false)) v
  rwa [h2,b.orthonormal.1,one_mul] at c

theorem proper : space false ⊔ space true ≠ ⊤ := by
  intro h
  obtain ⟨C,_,hc⟩ := DDM.ClosedSum.lift (space false) (space true) (by rw [h]; exact isClosed_univ)
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨u,hu,v,hv,he,hm⟩ := hc (b (n,true)) (by rw [h]; trivial)
  rw [b.orthonormal.1,mul_one] at hm
  exact (not_le_of_gt hn) ((forced n hu hv he).trans (max_le_iff.mp hm).2)

theorem example_slow {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ x : H, Tendsto (fun n : ℕ => (sequential space [false,true])^[n] x) atTop (𝓝 0) ∧
      ∀ n : ℕ, a n < ‖(sequential space [false,true])^[n] x‖ := by
  apply DDM.Slow.arbitrarily_slow space [false,true] _ _ ha
  · simpa only [total,sup_bot_eq] using dense
  · simpa only [total,sup_bot_eq] using proper

end DDM.Planes
