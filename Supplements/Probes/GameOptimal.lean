module
public import GameLower

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {B : Form V} {d w : V} {q l u m h : ℝ}

variable {n : ℕ} {a : V} {f : Load V}

def width (q : ℝ) (n : ℕ) (f : Load V) (a : V) :=
  (rate q^2)^n * One.spanWidth q f a

theorem PairAt.scaled {P : Plan V n} {γ : ℝ} (r : ℝ)
    (k : PairAt q B (q^2 • B) f P γ) :
    PairAt q B (q^2 • B) (r • f) P (r^2*γ) := by
  obtain ⟨G,H,x,y,g,h1,e,gx,hy,diff,order,spare⟩ := k
  refine ⟨G,H,r • x,r • y,g,h1,e,by rw [map_smul,gx],by rw [map_smul,hy],?_,order,?_⟩
  · rw [← diff,LinearMap.smul_apply,smul_eq_mul,map_sub,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    ring
  intro big
  obtain ⟨z,h0,hG,hH⟩ := spare big
  exact ⟨z,by rw [LinearMap.smul_apply,h0,smul_zero],hG,hH⟩

variable [FiniteDimensional ℝ V]

theorem lower_strategy (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (dim : 2*n+1 ≤ Module.finrank ℝ V) (P : Plan V n) :
    PairAt q B (q^2 • B) f P (width q n f a) := by
  have normalized : ∃ r : ℝ, ∃ d, a = r • d ∧ B d d = 1 := by
    by_cases hn : a = 0
    · obtain ⟨e,he⟩ := unit_exists hb (by omega)
      exact ⟨0,e,by rw [hn,zero_smul],he⟩
    exact One.unit_factor hb hn
  obtain ⟨r,d,eq,hd⟩ := normalized
  obtain ⟨s,st⟩ := first_step hq
  have pair := adverse hq hb hd (by norm_num) (by nlinarith only [hq]) st dim P
  simp only [slice,sub_self,zero_smul,add_zero,one_smul] at pair
  have fr : f = r • B d := by rw [← ha,eq,map_smul]
  have ww : width q n f a = r^2 * ((rate q^2)^n * spread 1 (q^2)) := by
    rw [width,One.spanWidth,fr,eq,LinearMap.smul_apply,map_smul,
      smul_eq_mul,smul_eq_mul,hd,spread,inv_one]
    ring
  rw [ww,fr]
  exact PairAt.scaled r pair

theorem upper_width (hb : PD B) (ha : B a = f) (hq : 1 < q) (n : ℕ) :
    ∃ P : Plan V n, Resolves B (q^2 • B) f P (width q n f a) := by
  have p := upper_strategy hb (One.cap_gap hb hq) ha (One.scaled_solution ha hq)
    hq (fun _ => le_rfl) n
  have e : One.spanWidth q f a = f (a-(q^2)⁻¹ • a) := by
    rw [One.spanWidth,map_sub,map_smul,smul_eq_mul]
    ring
  rwa [width,e]

/-- Exact deterministic minimax diameter after n adaptive, full reaction queries. -/
theorem adaptive_width (hb : PD B) (ha : B a = f) (hq : 1 < q)
    (dim : 2*n+1 ≤ Module.finrank ℝ V) (δ : ℝ) :
    (∃ P : Plan V n, Resolves B (q^2 • B) f P δ) ↔ width q n f a ≤ δ := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨G,H,x,y,g,k,e,gx,hy,diff,_,_⟩ := lower_strategy hb ha hq dim P
    rw [← diff]
    exact hP G H x y g k e gx hy
  intro hδ
  obtain ⟨P,hP⟩ := upper_width hb ha hq n
  exact ⟨P,fun G H x y g k e gx hy => (hP G H x y g k e gx hy).trans hδ⟩

end DDM.Probes.Game
