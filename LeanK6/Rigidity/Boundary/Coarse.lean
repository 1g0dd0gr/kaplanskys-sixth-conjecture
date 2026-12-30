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

public import LeanK6.Rigidity.Cohomology.Sphere.Node
public import LeanK6.Rigidity.PeriodMaps.Boundary
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.Coarse
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo.Rotate.Node
open Topology Filter

/-! The coarse curve is the Riemann sphere. In degree one it suffices to prove
that every connected covering is trivial. Lift the two affine charts at 1.
The lifts agree on the connected punctured affine line and give a section. -/

theorem line_cover {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {q : E → Line} (hq : IsCoveringMap q) (e : E) (he : q e = ↑(1:ℂ)) :
    Function.Injective q := by
  let a : C(ℂ, Line) := ⟨(↑), OnePoint.continuous_coe⟩
  let b : C(ℂ, Line) := ⟨reciprocal, reciprocal_continuous⟩
  obtain ⟨f,⟨hf,hf'⟩,-⟩ := hq.existsUnique_continuousMap_lifts a 1 e he
  obtain ⟨g,⟨hg,hg'⟩,-⟩ := hq.existsUnique_continuousMap_lifts b 1 e (by
    change q e = reciprocal 1
    rw [he,reciprocal_of_ne one_ne_zero,inv_one])
  have overlap : Set.EqOn f (fun z => g z⁻¹) {0}ᶜ := by
    refine hq.eqOn_of_comp_eqOn
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).isPreconnected
      f.continuous.continuousOn
      (g.continuous.comp_continuousOn (continuousOn_id.inv₀ (fun _ hx => hx))) ?_
      (show (1:ℂ) ∈ ({0} : Set ℂ)ᶜ from one_ne_zero) (by rw [hf,inv_one,hg])
    intro z hz
    change (q ∘ f) z = (q ∘ g) z⁻¹
    rw [congrFun hf' z, congrFun hg' z⁻¹]
    change (z : Line) = reciprocal z⁻¹
    rw [reciprocal_of_ne (inv_ne_zero hz), inv_inv]
  let s : Line → E := fun x => x.elim (g 0) f
  have cs : Continuous s := by
    apply (OnePoint.continuous_iff s).mpr
    refine ⟨?_,f.continuous⟩
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    apply ((g.continuous.tendsto 0).comp tendsto_inv₀_cobounded).congr'
    filter_upwards [show ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 by
      rw [Metric.cobounded_eq_cocompact]
      exact (isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz
    exact (overlap hz).symm
  have proj (x : Line) : q (s x) = x := by
    induction x using OnePoint.rec with
    | infty => exact (congrFun hg' 0).trans reciprocal_zero
    | coe z => exact congrFun hf' z
  have lift : s ∘ q = id := hq.eq_of_comp_eq (cs.comp hq.continuous) continuous_id
    (funext fun x => proj (q x)) e (by rw [Function.comp_apply,he]; exact hf)
  exact Function.LeftInverse.injective (f := q) (g := s) (fun x => congrFun lift x)

section Descent
variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  (N : Subgroup Γ) [N.Normal]

local notation "Y" => MulAction.orbitRel.Quotient N X
local notation "π" => Quotient.mk (MulAction.orbitRel N X)

/-- Action on the intermediate quotient by the period kernel. -/
def downstairs : Γ →* Function.End Y where
  toFun g := Quotient.map (g • ·) (by
    rintro a b ⟨n, rfl⟩
    refine ⟨⟨g * n.val * g⁻¹, Subgroup.Normal.conj_mem _ n.property g⟩,?_⟩
    change (g * n.val * g⁻¹) • (g • b) = g • (n.val • b)
    rw [← mul_smul, inv_mul_cancel_right, mul_smul])
  map_one' := by
    funext a
    induction a using Quotient.inductionOn with
    | _ a => exact congrArg π (one_smul Γ a)
  map_mul' g k := by
    funext a
    induction a using Quotient.inductionOn with
    | _ a => exact congrArg π (mul_smul g k a)

@[instance_reducible] def residual : MulAction (Γ ⧸ N) Y :=
  MulAction.ofEndHom (QuotientGroup.lift N (downstairs (X := X) N) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    funext a
    induction a using Quotient.inductionOn with
    | _ a => exact Quotient.sound (show MulAction.orbitRel N X (g • a) a from ⟨⟨g,hg⟩,rfl⟩)))

local instance : MulAction (Γ ⧸ N) Y := residual N

variable [ContinuousConstSMul Γ X]
  (q : X → Line) (hq : IsQuotientMap q) (orbit : ∀ x y, q x = q y ↔ x ∈ MulAction.orbit Γ y)
  (slices : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g • x = x)
  (inertia : ∀ (x : X) (g : Γ), g • x = x → g ∈ N)

include hq orbit slices inertia in
/-- Killing the inertia gives an ordinary covering of the coarse space. -/
theorem covering :
    ∃ f : Y → Line, IsQuotientCoveringMap f (Γ ⧸ N) ∧ ∀ x, f (π x) = q x := by
  let f : Y → Line := Quotient.lift q (by
    rintro x y ⟨n,h⟩
    exact (orbit x y).mpr ⟨n.val,h⟩)
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  refine ⟨f,?_,fun _ => rfl⟩
  refine { toIsQuotientMap := hπ.of_comp_iff.mp hq
           continuous_const_smul := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro g
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
    exact hπ.continuous_iff.mpr (hπ.continuous.comp (continuous_const_smul g))
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        constructor
        · intro h
          obtain ⟨g,hg⟩ := (orbit x y).mp h
          exact ⟨QuotientGroup.mk' N g,congrArg π hg⟩
        · rintro ⟨g,hg⟩
          obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
          rw [← hg]
          change q (g • y) = q y
          exact (orbit _ _).mpr ⟨g,rfl⟩
  · intro a
    induction a using Quotient.inductionOn with
    | _ x =>
      obtain ⟨U,hU,dis⟩ := slices x
      let : ContinuousConstSMul N X := ⟨fun n => continuous_const_smul n.val⟩
      have op : IsOpenMap π := isOpenMap_quotient_mk'_mul
      refine ⟨π '' U, op.image_mem_nhds hU, ?_⟩
      rintro g ⟨_,⟨_,⟨a,ha,rfl⟩,rfl⟩,⟨b,hb,e⟩⟩
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
      change π b = π (g • a) at e
      obtain ⟨n,hn⟩ := Quotient.exact e
      have mem : n.val * g ∈ N := inertia x _ (dis _ ⟨b,⟨a,ha,(mul_smul n.val g a).trans hn⟩,hb⟩)
      exact (QuotientGroup.eq_one_iff g).mpr ((N.mul_mem_cancel_left n.property).mp mem)

variable [PreconnectedSpace X]

include hq orbit slices inertia in
theorem generated_by_inertia (g : Γ) : g ∈ N := by
  obtain ⟨f,hf,_⟩ := covering N q hq orbit slices inertia
  obtain ⟨e,he⟩ := hf.surjective ↑(1:ℂ)
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have : PreconnectedSpace Y := hπ.surjective.denseRange.preconnectedSpace hπ.continuous
  have inj := line_cover hf.isCoveringMap e he
  have := hf.isCancelSMul
  have eq : QuotientGroup.mk' N g • e = (1 : Γ ⧸ N) • e := inj
    (by rw [hf.map_smul,hf.map_smul])
  exact (QuotientGroup.eq_one_iff g).mp (IsCancelSMul.right_cancel _ _ _ eq)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

include hq orbit slices in
/-- The degree-one coarse-space comparison for a trivial coefficient.
The translations on a finite stabilizer vanish by averaging. -/
theorem period (finite : ∀ x : X, (MulAction.stabilizer Γ x : Set Γ).Finite)
    (p : Period ℂ Γ V) (triv : ∀ g, p.T g = 1) : p.Principal := by
  have on_inertia (x : X) (g : Γ) (hg : g • x = x) : g ∈ p.kernel := by
    let H := MulAction.stabilizer Γ x
    have : Finite H := finite x
    obtain ⟨v,hv⟩ := (p.pull H.subtype).finite_group
    have eq : p.b g = v - p.T g v := hv ⟨g,hg⟩
    refine (p.mem_kernel g).mpr ⟨triv g,?_⟩
    rw [eq,triv]; exact sub_self _
  exact p.principal_iff.mpr ⟨0,fun g =>
    generated_by_inertia p.kernel q hq orbit slices on_inertia g 0⟩
end Descent

end LeanK6.Divisibility.BoundaryRigidity.Coarse
end
