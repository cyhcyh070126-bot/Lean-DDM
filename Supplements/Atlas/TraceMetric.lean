module
public import RestrictedBasis

@[expose] public section
noncomputable section
open DDM.KrylovTrace

namespace DDM.TraceMetric
variable {V U C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]

/-- No attainable residual correction improves the squared residual by more than δ². -/
def Gap (W : Submodule ℝ V) (e : V) (δ : ℝ) :=
  ∀ w ∈ W, ‖e‖^2 ≤ ‖e - w‖^2 + δ^2

private theorem scalar_bound {b d p : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 2 * (t*p) ≤ t^2*b^2 + d^2) :
    |p| ≤ d*b := by
  have hs := h (p / b^2)
  field_simp at hs
  have hh : p^2 ≤ (d*b)^2 := by nlinarith
  have hp : |p|^2 ≤ (d*b)^2 := by rwa [sq_abs]
  nlinarith [mul_nonneg hd hb.le]

theorem gap_iff (W : Submodule ℝ V) (e : V) {δ : ℝ} (hd : 0 ≤ δ) :
    Gap W e δ ↔ ∀ w ∈ W, |inner ℝ e w| ≤ δ * ‖w‖ := by
  constructor
  · intro h w hw
    by_cases hz : w = 0
    · simp [hz]
    apply scalar_bound (norm_pos_iff.mpr hz) hd
    intro t
    have ht := h (t • w) (W.smul_mem t hw)
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs] at ht
    linarith
  · intro h w hw
    rw [norm_sub_sq_real]
    linarith [(le_abs_self _).trans (h w hw),sq_nonneg (δ-‖w‖)]

theorem orthogonal_iff (W : Submodule ℝ V) (e : V) :
    Gap W e 0 ↔ e ∈ Wᗮ := by
  rw [gap_iff W e le_rfl, W.mem_orthogonal']
  simp

theorem all_errors (T : V →ₗ[ℝ] U) (J : U →ₗ[ℝ] V)
    (hadj : ∀ x y, inner ℝ (T x) y = inner ℝ x (J y))
    (W : Submodule ℝ V) [W.HasOrthogonalProjection] :
    (∀ e, Gap W e 0 → Gap (W.map T) (T e) 0) ↔ ∀ w ∈ W, J (T w) ∈ W := by
  simp only [orthogonal_iff]
  constructor
  · intro keep w hw
    have hmem : J (T w) ∈ Wᗮᗮ := by
      apply (Wᗮ.mem_orthogonal _).mpr
      intro e he
      rw [← hadj]
      exact ((W.map T).mem_orthogonal' _).mp (keep e he) _ (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    simpa only [Submodule.orthogonal_orthogonal] using hmem
  · intro inv e he
    apply ((W.map T).mem_orthogonal' _).mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [hadj]
    exact (W.mem_orthogonal' e).mp he _ (inv w hw)

/-- With an orthogonal partition, the dropped rows measure the stationarity defect. -/
theorem omitted (T : V →ₗ[ℝ] U) (H : V →ₗ[ℝ] C)
    (split : ∀ x y, inner ℝ x y = inner ℝ (T x) (T y) + inner ℝ (H x) (H y))
    {W : Submodule ℝ V} {e : V} (best : Gap W e 0) {δ : ℝ} (hd : 0 ≤ δ) :
    Gap (W.map T) (T e) δ ↔ ∀ w ∈ W, |inner ℝ (H e) (H w)| ≤ δ * ‖T w‖ := by
  have eq (w : V) (hw : w ∈ W) : |inner ℝ (T e) (T w)| = |inner ℝ (H e) (H w)| := by
    have h := (W.mem_orthogonal' e).mp ((orthogonal_iff W e).mp best) w hw
    rw [split] at h
    rw [eq_neg_of_add_eq_zero_left h,abs_neg]
  rw [gap_iff _ _ hd]
  constructor
  · intro h w hw
    rw [← eq w hw]
    exact h _ (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
  · rintro h _ ⟨w,hw,rfl⟩
    rw [eq w hw]
    exact h _ hw

def Near (A : V →ₗ[ℝ] V) (r : V) (m : ℕ) (v : V) (δ : ℝ) :=
  ∀ y ∈ space A r m, ‖r - A v‖^2 ≤ ‖r - A y‖^2 + δ^2

theorem near_iff (A : V →ₗ[ℝ] V) {r : V} {m : ℕ} {v : V} (hv : v ∈ space A r m) (δ : ℝ) :
    Near A r m v δ ↔ Gap ((space A r m).map A) (r - A v) δ := by
  constructor
  · intro h
    rintro _ ⟨y,hy,rfl⟩
    rw [sub_sub,← map_add]
    exact h _ (Submodule.add_mem _ hv hy)
  · intro h y hy
    have z := h _ (Submodule.mem_map.mpr ⟨y-v,Submodule.sub_mem _ hy hv,rfl⟩)
    rw [map_sub,show r - A v - (A y - A v) = r - A y by abel] at z
    exact z

theorem transfer (A : V →ₗ[ℝ] V) (B : U →ₗ[ℝ] U) (T : V →ₗ[ℝ] U) (H : V →ₗ[ℝ] C)
    (comm : ∀ x, T (A x) = B (T x))
    (split : ∀ x y, inner ℝ x y = inner ℝ (T x) (T y) + inner ℝ (H x) (H y))
    {r : V} {m : ℕ} {v : V} (hv : v ∈ space A r m) (best : Near A r m v 0)
    {δ : ℝ} (hd : 0 ≤ δ) :
    T v ∈ space B (T r) m ∧ (Near B (T r) m (T v) δ ↔
      ∀ w ∈ (space A r m).map A, |inner ℝ (H (r-A v)) (H w)| ≤ δ * ‖T w‖) := by
  have ht : T v ∈ space B (T r) m := by
    rw [← restriction A B T comm]
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  refine ⟨ht,?_⟩
  have he : B.comp T = T.comp A := LinearMap.ext fun x => (comm x).symm
  rw [near_iff B ht, ← restriction A B T comm, ← Submodule.map_comp, he,
      Submodule.map_comp, ← comm, ← map_sub]
  exact omitted T H split ((near_iff A hv 0).mp best) hd

end DDM.TraceMetric
