/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.SphereActions.Graft
public import LeanK6.Rigidity.SphereActions.Lift

@[expose] public section

set_option autoImplicit false

/-! §4.1. The twist about a collapsed cluster fixes the point of the real
chamber of the labelled spheres, since the turn of the small cluster is a
path close to this point. The same path shows that the r-th power of the
twist is a small motion of the labelled configurations. Hence continuous
maps from the space of labelled stable spheres lift through coverings. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

variable {m r : ℕ} [NeZero r]

/-- Real marks in the order of their labels form a strip about every run. -/
theorem Positive.strip {u : Roots m r} (h : Positive u) {l t : ℕ} (hl : l+t ≤ m) {i₀ : Fin m}
    (tight : Tight u (u.conf.val i₀) (run m l t)) :
    Strip u.conf (u.conf.val i₀) (run m l t) l t where
  bound := hl
  block k := by
    rw [h.principal.rank_one]
    exact Iff.rfl
  strip i hi j hj := by
    obtain ⟨x,-,e⟩ := h.marks
    have a := tight.isolated i hi j hj
    have b : ‖u.conf.val j - u.conf.val i₀‖ = |(u.conf.val j - u.conf.val i₀).re| := by
      rw [e,e,← Complex.ofReal_sub,Complex.norm_real,Complex.ofReal_re,Real.norm_eq_abs]
    rwa [b] at a

/-- The turns of a small cluster join a labelled configuration to its
images under the powers of the twist. -/
theorem turn_joined {y : Stable m r} (hy : y ∈ chamber m r) {l t : ℕ} (hl : l+t ≤ m) (ht : 1 ≤ t)
    (h : Collapsed y (run m l t)) {O : Set (Labelled m r)} (hO : O ∈ 𝓝 (lifted y)) :
    ∃ e : Univ m, ∀ k : ℕ, JoinedIn (Labelled.param r ⁻¹' O) e (twist m l t ^ k • e) := by
  obtain ⟨q,h₁,-,h₂⟩ := exists_unital hy univ_mem
  have near : ∀ᶠ y' in 𝓝 y, Labelled.point y' q ∈ O ∧ y' ∈ q.V := by
    have c : ContinuousAt (fun y' => Labelled.point y' q) y := by
      refine Labelled.continuousAt_of continuousAt_id q h₁ ?_
      filter_upwards [q.opens.mem_nhds h₁] with y' h
      exact Labelled.patch_point h
    rw [lifted_eq hy h₁ h₂] at hO
    exact (c.eventually hO).and (q.opens.mem_nhds h₁)
  let i₀ : Fin m := ⟨l,by omega⟩
  have hi₀ : i₀ ∈ run m l t := ⟨le_rfl,by change l < l+t; omega⟩
  obtain ⟨u,pu,tight,inside⟩ := ((chamber_frequently hy).and_eventually (h.whirl hi₀ near)).exists
  have strip := pu.strip hl tight
  obtain ⟨g,hg,g₀⟩ := Step.exists_flat (τ := crossing m) (spin_continuous tight.isolated) (0 : ℝ) 1
  refine ⟨pu.univ,fun k => ?_⟩
  -- the turned spheres
  let L : ℝ := k * (2*Real.pi)
  let γ : Path (whirl tight 0) (whirl tight L) := {
    toFun := fun s => whirl tight (s*L)
    continuous_toFun := (whirl_continuous tight).comp (by fun_prop)
    source' := by rw [Set.Icc.coe_zero,zero_mul]
    target' := by rw [Set.Icc.coe_one,one_mul] }
  have zero : whirl tight 0 = u := whirl_zero tight
  obtain ⟨Γ,l₁,l₂,-,l₄⟩ := lift_inside q γ (fun s => (inside _).2) (b := 1) (by
      rw [map_one,zero]
      refine (h₂ u ?_ pu).symm
      have := (inside 0).2
      rwa [zero] at this) (by
      rw [inv_one,one_smul,zero]
      exact pu.principal)
  have inO (s : unitInterval) : Labelled.param r (Γ s) ∈ O := by
    rw [l₄]
    exact (inside _).1
  have start : Γ 0 = pu.univ := by
    refine Univ.ext ?_ (l₂.trans pu.univ_label.symm)
    rw [l₁,γ.source,zero]
    rfl
  -- the label after k turns
  have f₁ : (crossing m).Flat (fun s : unitInterval => spin u.conf tight.isolated (s*L))
      fun s => (Γ s).label := by
    intro s
    filter_upwards [(Γ.continuous.tendsto s).eventually (Univ.label_near (Γ s))] with s' hs
    rw [hs,l₁,l₁]
    exact congrArg _ ((whirl_conf tight _).cross (whirl_conf tight _))
  have f₂ := hg.comp (k := fun s : unitInterval => (s : ℝ)*L) (by fun_prop)
  have tr := f₁.transport f₂ 0 1
  have lab : (Γ 1).label = twist m l t ^ k := by
    rw [l₂,inv_one,one_mul] at tr
    rw [tr]
    change (g (((0 : unitInterval) : ℝ)*L))⁻¹ * g (((1 : unitInterval) : ℝ)*L) = _
    rw [Set.Icc.coe_zero,Set.Icc.coe_one,zero_mul,one_mul,
      hg.period (fun θ => spin_period tight.isolated θ) k,strip.full_turn hg]
  have pos : positions m (twist m l t ^ k) = 1 := by
    rw [← windings_right]
    exact ordered_right ((ordered m).pow_mem (twist_pure m l t) k)
  have full : spin u.conf tight.isolated L = u.conf := by
    have p (k : ℕ) : spin u.conf tight.isolated (k * (2*Real.pi)) = u.conf := by
      induction k with
      | zero => rw [Nat.cast_zero,zero_mul,spin_zero]
      | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,spin_period,ih]
    exact p k
  have j₁ : JoinedIn (Labelled.param r ⁻¹' O) pu.univ (Γ 1) := ⟨⟨Γ,start,rfl⟩,inO⟩
  have j₂ : JoinedIn (Labelled.param r ⁻¹' O) (Γ 1) (twist m l t ^ k • pu.univ) := by
    refine (joined_same (r := r) ?_ ?_).mono ?_
    · rw [lab,Univ.smul_label,pu.univ_label,mul_one]
    · rw [l₁,γ.target,Univ.smul_proj,pos,inv_one]
      have := whirl_conf tight L
      rw [full] at this
      exact this
    · rintro z hz
      rw [Set.mem_preimage,Set.mem_singleton_iff] at hz
      rw [Set.mem_preimage,hz]
      exact inO 1
  exact j₁.trans j₂

/-- The space of labelled stable spheres is Hausdorff. -/
instance : T2Space (Labelled m r) := ⟨fun p q ne => by
  by_cases h : p.proj = q.proj
  · exact Labelled.isCoveringMap.isSeparatedMap p q h ne
  · obtain ⟨U,V,oU,oV,hU,hV,d⟩ := t2_separation h
    exact ⟨_,_,oU.preimage Labelled.continuous_proj,oV.preimage Labelled.continuous_proj,hU,hV,
      d.preimage _⟩⟩

/-- The twist about a collapsed cluster fixes the points of the chamber. -/
theorem lifted_fixed {y : Stable m r} (hy : y ∈ chamber m r) {l t : ℕ} (hl : l+t ≤ m)
    (h : Collapsed y (run m l t)) : twist m l t • lifted y = lifted y := by
  by_cases ht : t = 0
  · subst ht
    exact one_smul _ _
  by_contra ne
  obtain ⟨U,V,oU,oV,hU,hV,d⟩ := t2_separation ne
  have near : (fun p : Labelled m r => twist m l t • p) ⁻¹' U ∩ V ∈ 𝓝 (lifted y) :=
    inter_mem ((continuous_const_smul _).continuousAt.preimage_mem_nhds (oU.mem_nhds hU))
      (oV.mem_nhds hV)
  obtain ⟨e,he⟩ := turn_joined hy hl (by omega) h near
  have j := he 1
  rw [pow_one] at j
  have a : twist m l t • Labelled.param r e ∈ U := j.source_mem.1
  have b : Labelled.param r (twist m l t • e) ∈ V := j.target_mem.2
  rw [Labelled.param_smul] at b
  exact Set.disjoint_left.mp d a b

theorem JoinedIn.shift {S X : Type*} [TopologicalSpace S] {G : Type*} [Group G] [MulAction G S]
    [MulAction G X] [ContinuousConstSMul G S] {P : S → X} (hP : ∀ (g : G) e, P (g • e) = g • P e)
    {O : Set X} (c : G) {e e' : S} (h : JoinedIn (P ⁻¹' ((fun x => c • x) ⁻¹' O)) e e') :
    JoinedIn (P ⁻¹' O) (c • e) (c • e') := by
  obtain ⟨γ,hγ⟩ := h
  refine ⟨γ.map (continuous_const_smul c),fun s => ?_⟩
  change P (c • γ s) ∈ O
  rw [hP]
  exact hγ s

variable (m r) in
/-- The labelled configurations parametrize the space of labelled stable
spheres, with the r-th powers of the twists as small motions. -/
theorem paving : Paving (Labelled.param (m := m) r) (relators m r) where
  cont := Labelled.param_continuous
  move n := continuous_const_smul n.val
  along n e := by
    change Labelled.param r (n.val • e) = _
    rw [Labelled.param_smul,Labelled.relators_smul n.property]
  dense := Labelled.param_dense
  join p O hO := by
    obtain ⟨O',hO',h⟩ := param_join p hO
    refine ⟨O',hO',fun e e' h₁ h₂ => ?_⟩
    obtain ⟨n,hn,j⟩ := h e e' h₁ h₂
    exact ⟨⟨n,hn⟩,j⟩
  small := by
    let A := Subgroup.closure {n : relators m r | ∃ x, ∀ O ∈ 𝓝 x, ∃ e : Univ m,
      JoinedIn (Labelled.param r ⁻¹' O) e (n • e)}
    have le : relators m r ≤ A.map (relators m r).subtype := by
      change Subgroup.closure (Group.conjugatesOfSet _) ≤ _
      rw [Subgroup.closure_le]
      intro x hx
      obtain ⟨_,⟨l,t,hl,rfl⟩,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨c,rfl⟩ := isConj_iff.mp conj
      refine ⟨⟨c * twist m l t ^ r * c⁻¹,
        (inferInstance : (relators m r).Normal).conj_mem _ (twist_relator hl) c⟩,
        Subgroup.subset_closure ?_,rfl⟩
      by_cases ht : t = 0
      · subst ht
        obtain ⟨p⟩ : Nonempty (Labelled m r) := ⟨Labelled.param r (Univ.base m)⟩
        refine ⟨p,fun O hO => ?_⟩
        obtain ⟨V,hV,o,hp⟩ := mem_nhds_iff.mp hO
        obtain ⟨e,he⟩ := Labelled.param_dense.exists_mem_open o ⟨p,hp⟩
        refine ⟨e,?_⟩
        change JoinedIn _ e ((c * 1 ^ r * c⁻¹) • e)
        rw [one_pow,mul_one,mul_inv_cancel,one_smul]
        exact JoinedIn.refl (hV he)
      · obtain ⟨y,hy,hc⟩ := exists_collapsed (r := r) hl (by omega)
        refine ⟨c • lifted y,fun O hO => ?_⟩
        obtain ⟨e,he⟩ := turn_joined hy hl (by omega) hc
          ((continuous_const_smul c).continuousAt.preimage_mem_nhds hO)
        refine ⟨c • e,?_⟩
        have j := JoinedIn.shift (P := Labelled.param (m := m) r) Labelled.param_smul c (he r)
        change JoinedIn _ (c • e) ((c * twist m l t ^ r * c⁻¹) • c • e)
        rwa [smul_smul,inv_mul_cancel_right,← smul_smul]
    change A = ⊤
    rw [eq_top_iff]
    rintro ⟨x,hx⟩ -
    obtain ⟨z,hz,e⟩ := le hx
    have : z = ⟨x,hx⟩ := Subtype.ext e
    rwa [← this]

instance : PreconnectedSpace (Labelled m r) := (paving m r).connected

end LeanK6.PeriodMaps.Spheres
end
