module
public import VanishingDefect

@[expose] public section
noncomputable section
open Filter Topology DDM.VanishingDefect
namespace DDM.OverlapMany

variable {J K : Type} [Fintype J]
variable {T : ℕ} {c w q : ℝ} {P : J → Finset K}

/-- At node j the extended local errors from P j are added with relaxation w. -/
def assemble (P : J → Finset K) (w : ℝ) (e : K → J → ℝ) (j : J) :=
  w * ∑ i ∈ P j, e i j

theorem bound (hw : 0 ≤ w) (hc : 0 ≤ c) (ht : ∀ j, (P j).card ≤ T)
    (e : K → J → ℝ) (he : ∀ j, ∀ i ∈ P j, |e i j| ≤ c) :
    ‖assemble P w e‖ ≤ w*T*c := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [assemble,Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  calc
    _ ≤ ∑ i ∈ P j, |e i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ P j, c := Finset.sum_le_sum (he j)
    _ = ((P j).card : ℝ)*c := by simp
    _ ≤ (T : ℝ)*c := mul_le_mul_of_nonneg_right (by exact_mod_cast ht j) hc

variable {X U : ℕ → J → ℝ} {F : (J → ℝ) → J → ℝ} {e : ℕ → K → J → ℝ}

def Update (P : J → Finset K) (w : ℝ) (F : (J → ℝ) → J → ℝ)
    (e : ℕ → K → J → ℝ) (X : ℕ → J → ℝ) :=
  ∀ n, X (n+1) = F (X n) + assemble P w (e n)

theorem comparison (hq : 0 ≤ q) (hs : q < 1)
    (hf : ∀ x y, ‖F x-F y‖ ≤ q*‖x-y‖)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (ht : ∀ j, (P j).card ≤ T)
    (he : ∀ n j, ∀ i ∈ P j, |e n i j| ≤ c)
    (hu : ∀ n, U (n+1) = F (U n)) (hx : Update P w F e X) (h0 : X 0 = U 0)
    (n : ℕ) :
    ‖X n - U n‖ ≤ w*T*c/(1-q)*(1-q^n) := by
  have step (k) : ‖X (k+1)-U (k+1)‖ ≤ q*‖X k-U k‖+w*T*c := by
    rw [hu,hx k,add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hf _ _) (bound hw hc ht (e k) (he k)))
  simpa only [h0,sub_self,norm_zero,mul_zero,zero_add] using
    Error.tube (e := fun k => ‖X k-U k‖) hq hs step n

theorem defect_eq (hx : Update P w F e X) :
    defect F X = fun n => assemble P w (e n) := by
  funext n
  rw [defect,hx n,add_sub_cancel_left]

theorem exact_iff (hq : 0 ≤ q) (hs : q < 1)
    (hf : ∀ x y, ‖F x-F y‖ ≤ q*‖x-y‖) (hx : Update P w F e X)
    {z : J → ℝ} (hz : F z = z) :
    Tendsto X atTop (𝓝 z) ↔
      Tendsto (fun n => assemble P w (e n)) atTop (𝓝 0) := by
  rw [at_point hq hs hf X z,defect_eq hx,hz,sub_self]

theorem any_limit_iff (hq : 0 ≤ q) (hs : q < 1)
    (hf : ∀ x y, ‖F x-F y‖ ≤ q*‖x-y‖) (hx : Update P w F e X) :
    (∃ z, Tendsto X atTop (𝓝 z)) ↔
      ∃ b, Tendsto (fun n => assemble P w (e n)) atTop (𝓝 b) := by
  rw [converges_iff hq hs hf X,defect_eq hx]

theorem sufficient (hq : 0 ≤ q) (hs : q < 1)
    (hf : ∀ x y, ‖F x-F y‖ ≤ q*‖x-y‖) (hx : Update P w F e X)
    {z : J → ℝ} (hz : F z = z)
    (he : ∀ j, ∀ i ∈ P j, Tendsto (fun n => e n i j) atTop (𝓝 0)) :
    Tendsto X atTop (𝓝 z) := by
  rw [exact_iff hq hs hf hx hz]
  apply tendsto_pi_nhds.mpr
  intro j
  have hh := (tendsto_finsetSum (P j) (fun i hi => he j i hi)).const_mul w
  simpa [assemble] using hh

theorem cancellation (a : ℕ → ℝ) (w : ℝ) (n : ℕ) :
    assemble (fun _ : Unit => (Finset.univ : Finset (Fin 2))) w
      (fun i _ => if i = 0 then a n else -a n) = 0 := by
  funext j
  simp [assemble,Fin.sum_univ_two]

end DDM.OverlapMany
