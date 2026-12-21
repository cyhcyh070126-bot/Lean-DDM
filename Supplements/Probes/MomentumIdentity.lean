module
public import MomentumScale

@[expose] public section
noncomputable section
namespace DDM.Probes.Game
namespace Momentum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B A : Form V} {Z : V →ₗ[ℝ] V} {q t : ℝ}
variable {x y a : V} {f : Load V}

def charge (A : Form V) (Z : V →ₗ[ℝ] V) (e v : V) :=
  A e e + A v v - A (Z v) (Z v)

def tracks (Z : V →ₗ[ℝ] V) (t : ℝ) (p e v : V) :=
  v - Z (Z v) + Z e = -t • p

theorem rotate (sa : Pos A) (sym : ∀ x y, A (Z x) y = A x (Z y))
    (e v : V) (t : ℝ) :
    let w := (-t) • (e + Z v)
    charge A Z (Z w + t • v) w = t^2 * charge A Z e v := by
  intro w
  have h := sa.expand (Z w) v 1 t
  rw [one_smul,sym w v] at h
  unfold charge
  rw [h]
  simp only [w,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,
    sa.1.eq (Z v) e]
  ring

theorem propagate (sa : Pos A) (sym : ∀ x y, A (Z x) y = A x (Z y))
    {p e v r : V} (tr : tracks Z t p e v)
    (hr : r = (-2*t) • Z e - t^2 • p) :
    ∃ w, tracks Z t e r w ∧ charge A Z r w = t^2 * charge A Z e v := by
  let w := (-t) • (e + Z v)
  have eq : r = Z w + t • v := by
    have e1 := congrArg (fun x => t • x) tr
    change t • (v - Z (Z v) + Z e) = t • (-t • p) at e1
    rw [hr]
    unfold w
    rw [map_smul,map_add]
    calc
      _ = (-2*t) • Z e + t • (-t • p) := by module
      _ = _ := by rw [← e1]; module
  refine ⟨w,?_,?_⟩
  · rw [tracks,eq]
    simp only [w,map_add,map_smul]
    module
  rw [eq]
  exact rotate sa sym e v t

theorem init_eq (hq : 1 < q) (ha : a = y + half q • (y + Z y)) :
    q⁻¹ • a - y = Z ((half q / q) • y) + rate q • ((half q / q) • y) := by
  have hp : 0 < q := by linarith
  have hh : 0 < q+1 := by linarith
  have k : q⁻¹ * (1+half q) - 1 = rate q * (half q / q) := by
    unfold half rate
    field_simp
    ring
  rw [ha,map_smul Z]
  calc
    _ = (half q / q) • Z y + (q⁻¹*(1+half q)-1) • y := by rw [div_eq_mul_inv]; module
    _ = _ := by rw [k,smul_smul]

theorem init_track (hq : 1 < q) (ha : a = y + half q • (y + Z y)) :
    tracks Z (rate q) (-(q⁻¹ • a)-y) (q⁻¹ • a-y) ((half q/q) • y) := by
  let v := (half q/q) • y
  have hp : 0 < q := by linarith
  have hh : 0 < q+1 := by linarith
  have k : (1-rate q^2)*(half q/q) = 2*rate q := by
    unfold half rate
    field_simp
    ring
  have hv : (1-rate q^2) • v = (2*rate q) • y := by
    unfold v
    rw [smul_smul,k]
  have he : q⁻¹ • a-y = Z v + rate q • v := init_eq hq ha
  unfold tracks
  change v - Z (Z v) + Z (q⁻¹ • a-y) = _
  rw [he,map_add Z,map_smul Z (rate q) v]
  calc
    _ = (1-rate q^2) • v + rate q • (Z v + rate q • v) := by module
    _ = _ := by rw [hv,← he]; module

end Momentum

end DDM.Probes.Game
