module
public import InverseForms

@[expose] public section
noncomputable section
namespace DDM.Probes
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]

variable {D N M : Form X} {B F A : Form V}
variable {T : X →ₗ[ℝ] V}

/-- Zero interior forcing. The reaction on any virtual displacement is
the condensed reaction on its trace. -/
def Condenses (T : X →ₗ[ℝ] V) (N : Form X) (B : Form V) : Prop :=
  ∀ x, ∃ u, T u = x ∧ N u = T.dualMap (B x)

def Realizable (T : X →ₗ[ℝ] V) (N M : Form X) (A : Form V) :=
  ∃ K, Fits N M K ∧ Condenses T K A

theorem Condenses.definite (hc : Condenses T N B) (hn : PD N) : PD B := by
  have pos (x : V) (hx : x ≠ 0) : 0 < B x x := by
    obtain ⟨u,hu,e⟩ := hc x
    have h := hn.2 u (fun hu0 => hx (hu.symm.trans (by rw [hu0,map_zero])))
    rw [e,LinearMap.dualMap_apply,hu] at h
    exact h
  refine ⟨⟨?_,?_⟩,pos⟩
  · constructor
    intro x y
    obtain ⟨u,hu,e⟩ := hc x
    obtain ⟨v,hv,g⟩ := hc y
    have h := hn.1.1.eq u v
    rw [e,g,LinearMap.dualMap_apply,LinearMap.dualMap_apply,hv,hu] at h
    exact h
  intro x
  by_cases hx : x = 0
  · simp [hx]
  exact (pos x hx).le

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]

theorem condense_iff {H : Form (Load X)} {P : Form (Load V)}
    (hn : PD N) (hb : PD B) (en : Reciprocal N H) (eb : Reciprocal B P) :
    Condenses T N B ↔ pull T.dualMap H = P := by
  constructor
  · intro h
    apply LinearMap.ext
    intro f
    obtain ⟨x,rfl⟩ := hb.solve f
    obtain ⟨u,hu,e⟩ := h x
    apply LinearMap.ext
    intro g
    rw [pull_eval,← e,en,eb,LinearMap.dualMap_apply,hu]
  intro h x
  obtain ⟨u,e⟩ := hn.solve (T.dualMap (B x))
  refine ⟨u,?_,e⟩
  apply (Module.evalEquiv ℝ V).injective
  apply LinearMap.ext
  intro g
  change g (T u) = g x
  rw [← eb x g,← h,pull_eval,← e,en]
  rfl

/-- The Schur image of a full positive definite order interval is exactly
the interval of the condensed bounds. The proof compresses the inverse
interval and lifts through a possibly singular gap. -/
theorem trace_interval (hn : PD N) (hd : Pos (M-N)) (hb : Condenses T N B)
    (hf : Condenses T M F) (A : Form V) :
    Fits B F A ↔ Realizable T N M A := by
  have hm := hn.increase hd
  have lb := hb.definite hn
  have uf := hf.definite hm
  obtain ⟨H,ph,en⟩ := hn.inverse
  obtain ⟨G,pg,em⟩ := hm.inverse
  obtain ⟨P,pp,eb⟩ := lb.inverse
  obtain ⟨Q,pq,ef⟩ := uf.inverse
  have eh := (condense_iff hn lb en eb).mp hb
  have eg := (condense_iff hm uf em ef).mp hf
  have gap := (inverse_order hn hm ph pg en em).mp hd
  constructor
  · intro ha
    have pa := lb.increase ha.1
    obtain ⟨W,pw,ea⟩ := pa.inverse
    have hw := (inverse_interval lb uf pa pp pq pw eb ef ea).mp ha
    rw [← eg,← eh] at hw
    obtain ⟨J,hj,ej⟩ := (compress_interval gap T.dualMap).mp hw
    have pj := pg.increase hj.1
    obtain ⟨K,pk,ek⟩ := dual_inverse pj
    exact ⟨K,(inverse_interval hn hm pk ph pg pj en em ek).mpr hj,
      (condense_iff pk pa ek ea).mpr ej⟩
  rintro ⟨K,hk,ck⟩
  have pk := hn.increase hk.1
  have pa := ck.definite pk
  obtain ⟨J,pj,ek⟩ := pk.inverse
  obtain ⟨W,pw,ea⟩ := pa.inverse
  have hj := (inverse_interval hn hm pk ph pg pj en em ek).mp hk
  have ej := (condense_iff pk pa ek ea).mp ck
  apply (inverse_interval lb uf pa pp pq pw eb ef ea).mpr
  rw [← eg,← eh]
  exact (compress_interval gap T.dualMap).mpr ⟨J,hj,ej⟩

theorem sampled_lift (hn : PD N) (hd : Pos (M-N)) (hb : Condenses T N B)
    (hf : Condenses T M F) {P Q : Form V} {xs : Samples V}
    (hc : condition B F xs = some (P,Q)) :
    Fits P Q A ↔ Realizable T N M A ∧ Agrees A xs := by
  rw [(condition_exact hc).2,trace_interval hn hd hb hf]

end DDM.Probes
