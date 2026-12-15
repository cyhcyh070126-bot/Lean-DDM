module

public import DDM.Many
public import DDM.VonNeumann

@[expose] public section
/-! Halperin's cyclic projection theorem, real Hilbert case.
The list is in order of application. No closed-sum hypothesis is used. -/
open Filter Topology
open DDM.Many DDM.Projection
noncomputable section
namespace DDM.Cyclic

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (P : I → Submodule ℝ V) [∀ i, (P i).HasOrthogonalProjection]

def product : List I → V →L[ℝ] V
  | [] => ContinuousLinearMap.id ℝ V
  | i :: l => (product l).comp (ContinuousLinearMap.id ℝ V - (P i).starProjection)

theorem product_apply (l : List I) (x : V) : product P l x = sequential P l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (correct (P i) x)

theorem nonexpansive (l : List I) (x : V) : ‖product P l x‖ ≤ ‖x‖ := by
  rw [product_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp (drop_nonneg P l x))

theorem displacement (l : List I) (x : V) :
    ‖x - product P l x‖^2 ≤ (l.length:ℝ)*dropEnergy P l x := by
  induction l generalizing x with
  | nil => simp [product]
  | cons i l ih =>
    cases l with
    | nil => have h := energy (P i) x
             unfold correct at h
             simp [product_apply, sequential, correct, dropEnergy]
             linarith only [h]
    | cons j l =>
      let y := correct (P i) x
      let z := product P (j::l) y
      have hx : x - product P (i::j::l) x = (P i).starProjection x + (y-z) := by
        change x - z = _
        rw [← add_sub_assoc, show (P i).starProjection x + y = x by
          unfold y correct; exact add_sub_cancel _ _]
      rw [hx, List.length_cons, Nat.cast_succ, split_drop]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      exact combine (by rw [List.length_cons,Nat.cast_succ]; positivity) (ih y)

theorem regular (l : List I) (x : V) :
    Tendsto (fun n : ℕ => (product P l)^[n] x - (product P l)^[n+1] x) atTop (𝓝 0) := by
  let E (n : ℕ) := ‖(product P l)^[n] x‖ ^ 2
  have ha : Antitone E := antitone_nat_of_succ_le fun n => by
    unfold E
    rw [Function.iterate_succ_apply']
    exact pow_le_pow_left₀ (norm_nonneg _) (nonexpansive P l _) _
  have hb : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨n,rfl⟩
    exact sq_nonneg _⟩
  have ht := tendsto_atTop_ciInf ha hb
  have hd := (ht.sub ((tendsto_add_atTop_iff_nat 1).mpr ht)).const_mul (l.length:ℝ)
  rw [sub_self,mul_zero] at hd
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hd.eventually (gt_mem_nhds (pow_pos he 2))] with n hn
  rw [dist_zero_right]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  rw [Function.iterate_succ_apply']
  refine (displacement P l _).trans_lt ?_
  unfold E at hn
  rw [Function.iterate_succ_apply', product_apply P l ((product P l)^[n] x)] at hn
  exact hn

def gaps (l : List I) : Submodule ℝ V :=
  (ContinuousLinearMap.id ℝ V - product P l).range

theorem complement (l : List I) (y : V) :
    y ∈ (gaps P l)ᗮ ↔ ∀ i ∈ l, y ∈ (P i)ᗮ := by
  constructor
  · intro hy i hi
    have he : inner ℝ (y-product P l y) y = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy _ ⟨y,rfl⟩
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at he
    have hz := norm_sub_sq_real (product P l y) y
    have hd : dropEnergy P l y ≤ 0 := by
      rw [dropEnergy, ← product_apply]
      linarith only [he,hz,sq_nonneg ‖product P l y - y‖]
    have hp := (one_projection P hi y).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hd)
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hp (sq_nonneg _)))
    simpa only [h0,sub_zero] using
      (Submodule.sub_starProjection_mem_orthogonal (K := P i) y)
  · intro hy
    have keep (k : List I) (hk : ∀ i ∈ k, y ∈ (P i)ᗮ) (x : V) :
        inner ℝ (sequential P k x) y = inner ℝ x y := by
      induction k generalizing x with
      | nil => rfl
      | cons i k ih =>
        rw [sequential,ih (fun j hj => hk j (List.mem_cons_of_mem i hj)),correct,
          inner_sub_left, ((P i).mem_orthogonal _).mp (hk i (List.mem_cons_self ..)) _
            ((P i).starProjection_apply_mem _),sub_zero]
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨x,rfl⟩
    change inner ℝ (x-product P l x) y = 0
    rw [inner_sub_left,product_apply,keep l hy,sub_self]

theorem fixed (l : List I) {y : V} (hy : y ∈ (gaps P l)ᗮ) : product P l y = y := by
  have hz := (complement P l y).mp hy
  rw [product_apply]
  clear hy
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hp : correct (P i) y = y := by
      rw [correct, ← Submodule.starProjection_orthogonal_val]
      exact Submodule.starProjection_eq_self_iff.mpr (hz i (List.mem_cons_self ..))
    rw [sequential, hp]
    exact ih (fun j hj => hz j (List.mem_cons_of_mem i hj))

theorem iterate_sub (l : List I) (x y : V) (n : ℕ) :
    (product P l)^[n] (x-y) = (product P l)^[n] x - (product P l)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]

theorem vanish (l : List I) {x : V} (hx : x ∈ (gaps P l).topologicalClosure) :
    Tendsto (fun n : ℕ => (product P l)^[n] x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (gaps P l : Set V) from hx) (ε/2) (half_pos he)
  have small : Tendsto (fun n : ℕ => (product P l)^[n] w) atTop (𝓝 0) := by
    obtain ⟨y,rfl⟩ := hw
    change Tendsto (fun n : ℕ => (product P l)^[n] (y-product P l y)) atTop (𝓝 0)
    simpa only [iterate_sub, Function.iterate_succ_apply] using regular P l y
  filter_upwards [Metric.tendsto_nhds.mp small (ε/2) (half_pos he)] with n hn
  have hdist : dist ((product P l)^[n] x) ((product P l)^[n] w) ≤ dist x w := by
    rw [dist_eq_norm,← iterate_sub,dist_eq_norm]
    clear hn
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (nonexpansive P l _).trans ih
  exact (dist_triangle _ ((product P l)^[n] w) _).trans_lt
    ((add_lt_add (hdist.trans_lt hd) hn).trans_eq (add_halves ε))

variable [CompleteSpace V]

theorem schwarz (l : List I) (x : V) :
    Tendsto (fun n : ℕ => (sequential P l)^[n] x) atTop
      (𝓝 ((gaps P l)ᗮ.starProjection x)) := by
  let y := (gaps P l)ᗮ.starProjection x
  have hy := fixed P l ((gaps P l)ᗮ.starProjection_apply_mem x)
  have h : x-y ∈ (gaps P l).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.sub_starProjection_mem_orthogonal _
  have hf : ∀ n : ℕ, (product P l)^[n] y = y := fun n => Function.iterate_fixed hy n
  have ht := vanish P l h
  simp only [iterate_sub, hf] at ht
  rw [← show (⇑(product P l)) = sequential P l from funext (product_apply P l)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp ht)

theorem dense_iff (l : List I) :
    (∀ x : V, Tendsto (fun n : ℕ => (sequential P l)^[n] x) atTop (𝓝 0)) ↔
      (⨆ i : {i // i ∈ l}, P i.val).topologicalClosure = ⊤ := by
  have e : (gaps P l)ᗮ = (⨆ i : {i // i ∈ l}, P i.val)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    ext y
    rw [complement, Submodule.mem_iInf]
    exact ⟨fun h i => h i i.property, fun h i hi => h ⟨i,hi⟩⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ← e]
  constructor
  · intro h
    have z : (gaps P l)ᗮ = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      have hy' := tendsto_nhds_unique (schwarz P l y) (h y)
      rwa [Submodule.starProjection_eq_self_iff.mpr hy] at hy'
    rw [z, Submodule.bot_orthogonal_eq_top]
  · intro h x
    have z : (gaps P l)ᗮ = ⊥ := by
      have hh := congrArg Submodule.orthogonal h
      rwa [Submodule.orthogonal_orthogonal,Submodule.top_orthogonal_eq_bot] at hh
    have hz : (gaps P l)ᗮ.starProjection x = 0 :=
      (show (gaps P l)ᗮ.starProjection x ∈ (⊥ : Submodule ℝ V) from
        (le_of_eq z) ((gaps P l)ᗮ.starProjection_apply_mem x))
    rw [← hz]
    exact schwarz P l x

def project : List I → V → V
  | [], x => x
  | i::l, x => project l ((P i).starProjection x)

omit [CompleteSpace V] in
theorem as_corrections (l : List I) :
    project P l = sequential (fun i => (P i)ᗮ) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [project,sequential,ih,correct,Submodule.starProjection_orthogonal_val,sub_sub_cancel]

theorem halperin (l : List I) :
    ∃ S : Submodule ℝ V, ∃ _ : S.HasOrthogonalProjection,
      (∀ y : V, y ∈ S ↔ ∀ i ∈ l, y ∈ P i) ∧
      ∀ x : V, Tendsto (fun n : ℕ => (project P l)^[n] x) atTop (𝓝 (S.starProjection x)) := by
  let Q := fun i => (P i)ᗮ
  refine ⟨(gaps Q l)ᗮ, inferInstance, fun y => ?_, ?_⟩
  · simpa only [Q,Submodule.orthogonal_orthogonal] using complement Q l y
  · intro x
    rw [as_corrections]
    exact schwarz Q l x

end DDM.Cyclic
