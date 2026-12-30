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

public import LeanK6.Rigidity.SphereActions.Univ
public import LeanK6.Rigidity.SphereActions.Lift

@[expose] public section
noncomputable section
namespace SphereIntegrality
open LeanK6.PeriodMaps.Spheres Topology Filter

set_option autoImplicit false
set_option maxHeartbeats 400000

variable {S N X M Γ : Type*} [TopologicalSpace S] [Group N] [MulAction N S]
    [TopologicalSpace X] [Group M] [Group Γ] [MulAction Γ X] [ContinuousConstSMul Γ X]
    {π : S → X} (τ : Step X M)

theorem flat_of_paving [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (cov : Paving π N) (o : X) : ∃ f : X → M, τ.Flat id f ∧ f o = 1 := by
  obtain ⟨F,cont,proj,at_o⟩ := cov.exists_lift τ.space_covering continuous_id o
    (⟨o,(1 : M)⟩ : τ.Space) rfl
  refine ⟨fun x => Step.tag (F x),fun x => ?_,by exact congrArg Step.tag at_o⟩
  filter_upwards [(cont.tendsto x).eventually (τ.tag_near (F x))] with y hy
  rw [hy,proj,proj]

theorem all_of_flat [PreconnectedSpace X] {f : X → M} (hf : τ.Flat id f)
    (R : X → X → M → Prop) (comp : ∀ x y z a b, R x y a → R y z b → R x z (a*b))
    (small : ∀ x, ∀ᶠ y in 𝓝 x, R x y (τ.val x y) ∧ R y x (τ.val x y)⁻¹)
    (o : X) (init : f o = 1) (x : X) : R o x (f x) := by
  have loc : IsLocallyConstant fun y => R o y (f y) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [hf y,small y] with z hz hs
    change f z = f y * τ.val y z at hz
    apply propext
    constructor
    · intro h
      have e := comp o z y _ _ h hs.2
      rwa [hz,mul_inv_cancel_right] at e
    · intro h
      rw [hz]
      exact comp o y z _ _ h hs.1
  have h : R o o (f o) := by rw [init,← τ.self o]; exact (small o).self_of_nhds.1
  exact (loc.apply_eq_of_preconnectedSpace o x).mp h

variable [PreconnectedSpace X] (Q : Γ → X → M)
  (equiv : ∀ g x, ∀ᶠ y in 𝓝 x, τ.val (g • x) (g • y) * Q g y = Q g x * τ.val x y)

omit [PreconnectedSpace X] in
include equiv in
theorem flat_translate {f : X → M} (hf : τ.Flat id f) (g : Γ) :
    τ.Flat id (fun x => f (g • x) * Q g x) := by
  intro x
  filter_upwards [((continuous_const_smul g).tendsto x).eventually (hf (g • x)),equiv g x]
    with y hy e
  change f (g • y) = f (g • x) * τ.val (g • x) (g • y) at hy
  rw [hy,mul_assoc,e,← mul_assoc]
  rfl

include equiv in
theorem monodromy {f : X → M} (hf : τ.Flat id f) (o : X) (init : f o = 1)
    (mul : ∀ g h x, Q (g*h) x = Q g (h • x) * Q h x) :
    ∃ T : Γ →* M, ∀ g, T g = f (g • o) * Q g o := by
  let t (g : Γ) := f (g • o) * Q g o
  have law (g : Γ) (x : X) : f (g • x) * Q g x = t g * f x := by
    have eq := (flat_translate τ Q equiv hf g).unique (hf.mul_left (t g))
      (s := o) (by rw [init,mul_one])
    exact congrFun eq x
  have prod (g h : Γ) : t (g*h) = t g * t h := by
    unfold t
    rw [mul_smul,mul,← mul_assoc,law,mul_assoc]
  refine ⟨⟨⟨t,?_⟩,prod⟩,fun g => rfl⟩
  exact mul_eq_left.mp ((prod 1 1).symm.trans (congrArg t (one_mul 1)))

end SphereIntegrality
end
