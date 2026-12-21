module
public import EnergyWitness

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {L U A D : Form V} {a b y z : V} {t : ℝ} {f : Load V}

/-- The worst squared energy is attained at the center. Every trial admits a
witness with at least the additional lower-end energy of its deviation. -/
def Sharp (eligible : Form V → Prop) (L : Form V) (f : Load V) (c : V) (B : ℝ) : Prop :=
  (∀ A y, eligible A → A y = f → loss A c y ≤ B) ∧
  ∀ x, ∃ A y, eligible A ∧ A y = f ∧ loss A c y = B ∧ B + loss L x c ≤ loss A x y

variable {allowed : Form V → Prop} {c x : V} {B : ℝ}

theorem Sharp.unique (s : Sharp allowed L f c B) (hl : ∀ v, v ≠ 0 → 0 < L v v)
    (h : ∀ A y, allowed A → A y = f → loss A x y ≤ B) : x = c := by
  obtain ⟨M,v,hm,hv,_,hx⟩ := s.2 x
  by_contra hn
  have hp : 0 < loss L x c := hl _ (sub_ne_zero.mpr hn)
  linarith only [hp,hx,h M v hm hv]

theorem Sharp.change (s : Sharp allowed L f c B) {allowed' : Form V → Prop}
    (e : ∀ A, allowed A ↔ allowed' A) : Sharp allowed' L f c B :=
  funext (fun A => propext (e A)) ▸ s

theorem minimax_energy (hl : Pos L) (hd : Pos (U-L)) (ha : L a = f) (hb : U b = f)
    (ht : 0 < t) (ht' : t < 1) (hk : Pos (slack t L U))
    {h : V} (hh : slack t L U h h = 0) (hm : 0 < (U-L) h h) :
    Sharp (Fits L U) L f (blend t a b) (t*f (a-b)) :=
  ⟨fun _ _ hA hy => energy_upper hl hA ha hb ht hk hy,
    energy_adversary hl hd ha hb ht ht' hk hh hm⟩

/-- When there is no uncertainty, the minimum is zero even for a
semidefinite form provided the load is attainable. -/
theorem collapsed (ha : L a = f) : Sharp (Fits L L) L f a 0 := by
  have h : Fits L L L := by
    have e : L-L = 0 := by abel
    rw [Fits,e]
    exact ⟨pos_zero,pos_zero⟩
  constructor
  · intro A y he hy
    have e : A (a-y) = 0 := by rw [map_sub, he.fixed (v := a) rfl, ha, hy]; abel
    rw [loss,e,LinearMap.zero_apply]
  intro x
  exact ⟨L,a,h,ha,by simp [loss],by simp⟩

/-- A witness for the reduced problem satisfies every exact reaction sample
in the original experiment, even when the data vectors are dependent. -/
theorem conditional_energy {P Q : Form V} {xs : Samples V}
    (hc : condition L U xs = some (P,Q)) (hl : Pos L) (ha : P a = f) (hb : Q b = f)
    (ht : 0 < t) (ht' : t < 1) (hk : Pos (slack t P Q))
    {h : V} (hh : slack t P Q h h = 0) (hm : 0 < (Q-P) h h) :
    Sharp (fun M => Fits L U M ∧ Agrees M xs) P f (blend t a b) (t*f (a-b)) := by
  obtain ⟨hd,he⟩ := condition_exact hc
  have hp := hl.plus_gap (((he P).mp (endpoints hd (.inl rfl))).1.1)
  exact (minimax_energy hp hd ha hb ht ht' hk hh hm).change he

end DDM.Probes
