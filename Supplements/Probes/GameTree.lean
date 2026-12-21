module
public import OneQuery
public import CenterRun

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

/-- A deterministic policy. The continuation may depend on the entire observed column. -/
inductive Plan (V : Type*) [AddCommGroup V] [Module ℝ V] : ℕ → Type _
  | done : Plan V 0
  | ask {n : ℕ} (x : V) (next : Load V → Plan V n) : Plan V (n+1)

variable {n : ℕ}

/-- Both systems generate the same path and the same data along that path. -/
def Same (G H : Form V) : {k : ℕ} → Plan V k → Prop
  | _, .done => True
  | _, .ask x next => G x = H x ∧ Same G H (next (G x))

def Resolves (L U : Form V) (f : Load V) (P : Plan V n) (δ : ℝ) : Prop :=
  ∀ G H u v, Fits L U G → Fits L U H → Same G H P → G u = f → H v = f → f (u-v) ≤ δ

def pad : (n : ℕ) → Plan V n
  | 0 => .done
  | n+1 => .ask 0 fun _ => pad n

/-- A query on a lifted system uses only one column of the smaller system. -/
def simulate (K : Form V) (R : V →ₗ[ℝ] W) : {k : ℕ} → Plan V k → Plan W k
  | _, .done => .done
  | _, .ask x next => .ask (R x) fun z => simulate K R (next (K x + z.comp R))

theorem simulated (K : Form V) (R : V →ₗ[ℝ] W) {G H : Form W} {P : Plan V n}
    (h : Same G H (simulate K R P)) :
    Same (K + pull R G) (K + pull R H) P := by
  induction P with
  | done => trivial
  | ask x next ih =>
    rw [simulate, Same] at h
    rw [Same]
    constructor
    · change K x + (G (R x)).comp R = K x + (H (R x)).comp R
      rw [h.1]
    exact ih _ h.2

theorem upper_strategy [FiniteDimensional ℝ V] {L U : Form V} {f : Load V} {a b : V}
    (hl : PD L) (hg : Pos (U-L)) (ha : L a = f) (hb : U b = f)
    (hq : 1 < q) (cap : ∀ v, U v v ≤ q^2*L v v) (n : ℕ) :
    ∃ P : Plan V n, Resolves L U f P ((rate q^2)^n * f (a-b)) := by
  induction n generalizing L U a b with
  | zero =>
    refine ⟨.done, fun G H u v g h _ gu hv => ?_⟩
    rw [pow_zero,one_mul,map_sub,map_sub]
    have ph := hl.increase h.1
    exact sub_le_sub (compliance_order hl.1 g.1 ha gu) (compliance_order ph.1 h.2 hv hb)
  | succ n ih =>
    let x := blend (rate q) a b
    have branch (z : Load V) : ∃ P : Plan V n, Legal L U x z →
        Resolves (lower L x z) (upper U x z) f P ((rate q^2)^(n+1) * f (a-b)) := by
      by_cases ok : Legal L U x z
      · obtain ⟨u,v,hu,hv,_,rate'⟩ := after_center hl ha hb hq.le cap rfl ok
        have hp := ((posterior ok).mp (endpoints ok.2.2 (.inl rfl))).1.1
        have hs := ((posterior ok).mp (endpoints ok.2.2 (.inr rfl))).1.2
        obtain ⟨P,pp⟩ := ih (hl.increase hp) ok.2.2 hu hv (cap_nested hp hs cap)
        refine ⟨P,fun _ G H y r hG hH e gy hr => (pp G H y r hG hH e gy hr).trans ?_⟩
        rw [pow_succ (rate q^2) n,mul_assoc]
        exact mul_le_mul_of_nonneg_left rate' (pow_nonneg (sq_nonneg _) _)
      exact ⟨pad n, fun he => (ok he).elim⟩
    choose next hn using branch
    refine ⟨.ask x next,fun G H u v g h e gu hv => ?_⟩
    rw [Same] at e
    have ok := g.legal x
    exact hn _ ok G H u v ((posterior ok).mpr ⟨g,rfl⟩)
      ((posterior ok).mpr ⟨h,e.1.symm⟩) e.2 gu hv

end DDM.Probes.Game
