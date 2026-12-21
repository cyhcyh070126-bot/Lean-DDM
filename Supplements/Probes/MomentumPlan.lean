module
public import MomentumRun

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
namespace Momentum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B A : Form V} {Z : V →ₗ[ℝ] V} {q t : ℝ}
variable {x y a : V} {f : Load V}

variable (S : Load V → V) (f : Load V) (q : ℝ)

def advance (s : V × V) (z : Load V) : V × V :=
  (s.2,s.2 + rate q^2 • (s.2-s.1) + alpha q • S (f-z))

def plan : (k : ℕ) → V × V → Plan V k
  | 0, _ => .done
  | n+1, s => .ask s.2 fun z => plan n (advance S f q s z)

def decode : List (Load V) → V × V → V
  | [], s => s.2
  | z :: zs, s => decode zs (advance S f q s z)

def orbit (A : Form V) (s : V × V) : ℕ → V × V
  | 0 => s
  | n+1 =>
    let p := orbit A s n
    advance S f q p (A p.2)

theorem output (A : Form V) (s : V × V) (n : ℕ) :
    decode S f q (record A (plan S f q n s)) s = (orbit S f q A s n).2 := by
  have shift (k : ℕ) : ∀ r : V × V,
      orbit S f q A (advance S f q r (A r.2)) k = orbit S f q A r (k+1) := by
    induction k with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro r
      change advance S f q _ _ = advance S f q (orbit S f q A r (i+1)) _
      rw [← ih r]
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [plan,record,decode,ih,shift]

def start (a : V) (q : ℝ) := (-(q⁻¹ • a),q⁻¹ • a)

/-- The optimal recovery bound with a fixed reference solve S. Both the plan
and the output rule are specified independently of the unknown stiffness. -/
theorem implements [FiniteDimensional ℝ V] (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (solve : ∀ g, B (S g) = g) (n : ℕ) :
    Recovers B (q^2 • B) f (plan S f q n (start a q))
      (fun zs => decode S f q zs (start a q)) (rate q * width q n f a) := by
  intro A y fit hy
  let path := orbit S f q A (start a q)
  have run : Run B A f a q (fun i => (path i).1) (fun i => (path i).2) := by
    refine ⟨rfl,rfl,fun i => ⟨rfl,?_⟩⟩
    change B ((path i).2 + rate q^2 • ((path i).2 - (path i).1) +
      alpha q • S (f-A (path i).2)) = _
    rw [map_add B,map_smul B,solve]
  simp only [output]
  exact solver hb ha hq fit hy run n

end Momentum

end DDM.Probes.Game
