module

public import DDM.Edge

@[expose] public section
/-! Four compatible, continuous real-valued traces on a closed rectangle. -/
open Set DDM.Interior
noncomputable section
namespace DDM.Boundary

def Data (l r H : ℝ) (p q f g : ℝ → ℝ) : Prop :=
  ContinuousOn p (Icc 0 H) ∧ ContinuousOn q (Icc 0 H) ∧
  ContinuousOn f (Icc l r) ∧ ContinuousOn g (Icc l r) ∧
  p 0 = f l ∧ p H = g l ∧ q 0 = f r ∧ q H = g r

def Near (l r H : ℝ) (p q f g : ℝ → ℝ) (ε : ℝ) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
  (∀ y ∈ Icc 0 H, |val F (l,y) - p y| < ε ∧ |val F (r,y) - q y| < ε) ∧
  ∀ x ∈ Icc l r, |val F (x,0) - f x| < ε ∧ |val F (x,H) - g x| < ε

variable {l r H ε : ℝ} {p q f g : ℝ → ℝ}

theorem vertical (hh : 0 < H) (hne : r ≠ l) (he : 0 < ε)
    (hp : ContinuousOn p (Icc 0 H)) (hp0 : p 0 = 0) (hpH : p H = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ y, val F (l,y) = 0) ∧ (∀ x, val F (x,0) = 0 ∧ val F (x,H) = 0) ∧
      ∀ y ∈ Icc 0 H, |val F (r,y) - p y| < ε := by
  obtain ⟨a,⟨F,d,v,j,k⟩,ha⟩ := Edge.approximate hh (sub_ne_zero.mpr hne)
    (fun t => p t) (continuousOn_iff_continuous_domRestrict.mp hp)
    (fun t ht => ht.elim (fun e => (congrArg p e).trans hp0) (fun e => (congrArg p e).trans hpH)) he
  let G (z : ℂ) := F (z-l)
  have eq (x y : ℝ) : val G (x,y) = val F (x-l,y) := by
    unfold G val pt
    simp only [Complex.ofReal_sub]; congr 2; ring
  refine ⟨G, by unfold G; fun_prop, fun y => ?_, fun x => ?_, fun y hy => ?_⟩
  · rw [eq,sub_self,v]
  · rw [eq,eq]; exact j _
  · rw [eq,k ⟨y,hy⟩]; exact ha _

theorem horizontal (hr : l < r) {b c : ℝ} (hne : b ≠ c) (he : 0 < ε)
    (hf : ContinuousOn f (Icc l r)) (hfl : f l = 0) (hfr : f r = 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ x, val F (x,b) = 0) ∧ (∀ y, val F (l,y) = 0 ∧ val F (r,y) = 0) ∧
      ∀ x ∈ Icc l r, |val F (x,c) - f x| < ε := by
  have ht (t : Icc 0 (r-l)) : l + (t : ℝ) ∈ Icc l r :=
    ⟨le_add_of_nonneg_right t.property.1,by linarith [t.property.2]⟩
  have hc : Continuous (fun t : Icc 0 (r-l) => f (l+t)) :=
    hf.comp_continuous (by fun_prop) ht
  have hz (t : Icc 0 (r-l)) (h : (t : ℝ) = 0 ∨ (t : ℝ) = r-l) :
      f (l+t) = 0 := by
    rcases h with e|e
    · rw [e,add_zero,hfl]
    · rw [e,add_sub_cancel,hfr]
  obtain ⟨a,⟨F,d,v,j,k⟩,ha⟩ := Edge.approximate (sub_pos.mpr hr)
    (sub_ne_zero.mpr hne) _ hc hz he
  let G (z : ℂ) := F (b + (z-l)*Complex.I)
  have eq (x y : ℝ) : val G (x,y) = val F (b-y,x-l) := by
    unfold G val pt
    simp only [Complex.ofReal_sub,add_mul,sub_mul,mul_assoc,Complex.I_mul_I,mul_neg_one]
    congr 2; ring
  refine ⟨G, by unfold G; fun_prop, fun x => ?_, fun y => ?_, fun x hx => ?_⟩
  · rw [eq,sub_self,v]
  · rw [eq,eq,sub_self]; exact j _
  · let t : Icc 0 (r-l) := ⟨x-l, sub_nonneg.mpr hx.1, sub_le_sub hx.2 le_rfl⟩
    rw [eq,k t]
    simpa [t] using ha t

theorem corners_zero (hr : l < r) (hh : 0 < H) (he : 0 < ε)
    (h : Data l r H p q f g) (p0 : p 0 = 0) (pH : p H = 0)
    (q0 : q 0 = 0) (qH : q H = 0) : ∃ F, Near l r H p q f g ε F := by
  obtain ⟨cp,cq,cf,cg,a,b,c,d⟩ := h
  obtain ⟨P,dP,pv,ph,pe⟩ := vertical hh hr.ne he cp p0 pH
  obtain ⟨Q,dQ,qv,qh,qe⟩ := vertical hh hr.ne' he cq q0 qH
  obtain ⟨A,dA,ah,av,ae⟩ := horizontal hr hh.ne' he cf (a.symm.trans p0) (c.symm.trans q0)
  obtain ⟨B,dB,bh,bv,be⟩ := horizontal hr hh.ne he cg (b.symm.trans pH) (d.symm.trans qH)
  let R (z : ℂ) := P z + Q z + A z + B z
  have eq (pt) : val R pt = val P pt + val Q pt + val A pt + val B pt := rfl
  refine ⟨R, by unfold R; fun_prop, fun y hy => ?_, fun x hx => ?_⟩
  · rw [eq,eq,pv,qv,(av y).1,(av y).2,(bv y).1,(bv y).2]
    simpa only [zero_add,add_zero] using And.intro (pe y hy) (qe y hy)
  · rw [eq,eq,(ph x).1,(ph x).2,(qh x).1,(qh x).2,ah,bh]
    simpa only [zero_add,add_zero] using And.intro (ae x hx) (be x hx)

theorem bilinear (hr : l < r) (hh : 0 < H) (a b c d : ℝ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ val F (l,0) = a ∧ val F (l,H) = b ∧
      val F (r,0) = c ∧ val F (r,H) = d := by
  let R (A B C : ℝ) (z : ℂ) :=
    (a : ℂ) + A * (z-l) + B * ((z-l)*(-Complex.I)) + C * ((z-l)*(z-l)*(-Complex.I))
  have eq (A B C x y : ℝ) : val (R A B C) (x,y) =
      a + A*(x-l) + B*y + 2*C*(x-l)*y := by
    simp [val,R,pt]
    ring
  have hrl := (sub_pos.mpr hr).ne'
  have hh' := hh.ne'
  refine ⟨R ((c-a)/(r-l)) ((b-a)/H) ((d-b-c+a)/(2*(r-l)*H)),
    by unfold R; fun_prop,?_⟩
  simp only [eq,sub_self,mul_zero,add_zero]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp <;> ring

theorem prepare (hr : l < r) (hh : 0 < H) (he : 0 < ε)
    (h : Data l r H p q f g) : ∃ F, Near l r H p q f g ε F := by
  obtain ⟨R,dr,a,b,c,d⟩ := bilinear hr hh (p 0) (p H) (q 0) (q H)
  have cr : Continuous (val R) := Complex.continuous_re.comp (dr.continuous.comp pt_continuous)
  obtain ⟨cp,cq,cf,cg,e,j,k,t⟩ := h
  have aux : Data l r H (fun y => p y - val R (l,y)) (fun y => q y - val R (r,y))
      (fun x => f x - val R (x,0)) (fun x => g x - val R (x,H)) := by
    refine ⟨cp.sub ?_, cq.sub ?_, cf.sub ?_, cg.sub ?_, ?_⟩
    all_goals first | fun_prop | simp only [e,j,k,t,and_self]
  obtain ⟨F,df,vl,hl⟩ := corners_zero hr hh he aux (by rw [a,sub_self])
    (by rw [b,sub_self]) (by rw [c,sub_self]) (by rw [d,sub_self])
  have eq (z : ℝ × ℝ) (s : ℝ) :
      val (fun u => F u + R u) z - s = val F z - (s - val R z) := by
    change val F z + val R z - s = _
    ring
  refine ⟨fun u => F u + R u,by fun_prop,fun y hy => ?_, fun x hx => ?_⟩
  · rw [eq,eq]; exact vl y hy
  · rw [eq,eq]; exact hl x hx

end DDM.Boundary
