/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
Extension and projectivity of modules over the localized enveloping algebra.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Space

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

variable {X Y : Type v} [AddCommGroup X] [Module (B ⊗[k] Bᵐᵒᵖ) X]
  [AddCommGroup Y] [Module (B ⊗[k] Bᵐᵒᵖ) Y]

local notation "φ" => AlgHom.toRingHom (joint k j)
variable (X) in
def base : X →ₛₗ[φ] Space k S j X where
  toFun x := frac k S B x 1
  map_add' x y := frac_add k S B x y 1
  map_smul' t x := ((smul_frac k S B t x 1).symm.trans (localAction_joint k S j t _).symm)

theorem base_kill (x : X) : base k S j X x = 0 ↔
    ∃ p : both k S, outside k R B p.val • x = 0 := frac_zero k S B x 1

theorem base_smul (q : R ⊗[k] R) (x : X) :
    base k S j X (outside k R B q • x) = outside k R A q • base k S j X x := by
  rw [map_smulₛₗ]
  exact congrArg (fun t : L => t • base k S j X x) (joint_out k j q)

theorem base_span (z : Space k S j X) :
    ∃ (q : both k S) (x : X), outside k R A q.val • z = base k S j X x := by
  obtain ⟨x,q,hq⟩ : ∃ x q, z = (frac k S B x q : Space k S j X) :=
    casesFrac k S B (P:=fun w : At k S B X => ∃ x q, w = frac k S B x q)
      (fun x q => ⟨x,q,rfl⟩) z
  refine ⟨q,x,?_⟩
  rw [hq,← joint_out k j]
  change localAction k S j X _ _ = _
  rw [localAction_joint,smul_frac]
  change frac k S B (act k S B q x) q = frac k S B x 1
  simpa only [mul_one] using frac_cancel k S B x q 1

variable {U : Type v} [AddCommGroup U] [Module (A ⊗[k] Aᵐᵒᵖ) U]

/-- Localization of the action on a module is extension of scalars. -/
theorem extend_exists (f : X →ₛₗ[φ] U) :
    ∃ F : Space k S j X →ₗ[L] U, ∀ x, F (base k S j X x) = f x := by
  let : Module (R ⊗[k] R) X := outModule k R B X
  let : Module (R ⊗[k] R) U := outModule k R A U
  let h : X →ₗ[R ⊗[k] R] U :=
    { toFun := f
      map_add' := map_add _
      map_smul' := fun q x => (map_smulₛₗ f (outside k R B q) x).trans
        (congrArg (fun t : L => t • f x) (joint_out k j q)) }
  have hv (s : both k S) : IsUnit (algebraMap (R ⊗[k] R) (Module.End (R ⊗[k] R) U) s.val) :=
    (Module.End.isUnit_iff _).mpr (outer_unit k S j s).smul_bijective
  let G := LocalizedModule.lift (both k S) h hv
  let F : Space k S j X → U := G
  have hf (x : X) : F (base k S j X x) = f x := LocalizedModule.lift_mk_one _ h hv x
  have hc (s : R ⊗[k] R) (z : Space k S j X) :
      F (outside k R A s • z) = outside k R A s • F z := by
    rw [← joint_out k j]
    change F (localAction k S j X _ _) = joint k j (outside k R B s) • F z
    rw [localAction_joint, joint_out]
    have hh (w : At k S B X) : outside k R B s • w = (s • (show LocalizedModule (both k S) X from w)) := by
      induction w using casesFrac k S B with
      | h x p =>
        rw [smul_frac]
        exact (LocalizedModule.smul'_mk s x p).symm
    rw [hh]
    exact map_smul G s (show LocalizedModule (both k S) X from z)
  refine ⟨{toFun := F, map_add' := map_add G, map_smul' := ?_}, hf⟩
  intro a z
  change F (a • z) = a • F z
  obtain ⟨p,x,hp⟩ := base_span k S j z
  obtain ⟨q,t,hq⟩ := joint_span k S j a
  apply (outer_unit k S j q).smul_left_cancel.mp
  rw [← hc,← mul_smul,← mul_smul,hq]
  apply (outer_unit k S j p).smul_left_cancel.mp
  rw [← hc,← mul_smul,← mul_smul,← central k A p.val,mul_smul,mul_smul,hp,
    ← hc,hp,hf,← show base k S j X (t • x) = joint k j t • base k S j X x from
      map_smulₛₗ _ _ _,hf]
  exact map_smulₛₗ f _ _

def extend (f : X →ₛₗ[φ] U) : Space k S j X →ₗ[L] U := (extend_exists k S j f).choose

theorem extend_base (f : X →ₛₗ[φ] U) (x : X) : extend k S j f (base k S j X x) = f x :=
  (extend_exists k S j f).choose_spec x

theorem space_ext {F G : Space k S j X →ₗ[L] U}
    (h : ∀ x, F (base k S j X x) = G (base k S j X x)) : F = G := by
  apply LinearMap.ext
  intro z
  obtain ⟨p,x,hp⟩ := base_span k S j z
  apply (outer_unit k S j p).smul_left_cancel.mp
  rw [← map_smul,← map_smul,hp,h]

theorem extend_bijective (f : X →ₛₗ[φ] U)
    (kill : ∀ x, f x = 0 → ∃ p : both k S, outside k R B p.val • x = 0)
    (span : ∀ y, ∃ (p : both k S) (x : X), outside k R A p.val • y = f x) :
    Function.Bijective (extend k S j f) := by
  constructor
  · rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro z hz
    rw [mem_ker] at hz
    rw [Submodule.mem_bot]
    obtain ⟨p,x,hp⟩ := base_span k S j z
    apply (outer_unit k S j p).smul_left_cancel.mp
    rw [smul_zero,hp, base_kill]
    apply kill
    rw [← extend_base k S j f x,← hp,map_smul,hz,smul_zero]
  · intro y
    obtain ⟨p,x,hp⟩ := span y
    obtain ⟨z,hz⟩ := (outer_unit k S j p).smul_bijective.2 (base k S j X x)
    refine ⟨z, (outer_unit k S j p).smul_left_cancel.mp ?_⟩
    rw [← map_smul,hp,← extend_base k S j f x,← hz]

instance [Projective T X] : Projective L (Space k S j X) := by
  apply Projective.of_lifting_property
  intro M N _ _ _ _ f g hf
  let : Module T M := Module.compHom M φ
  let : Module T N := Module.compHom N φ
  let f₀ : M →ₗ[T] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun t x => map_smul f (joint k j t) x }
  let g₀ : X →ₗ[T] N :=
    { toFun x := g (base k S j X x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun t x => by rw [map_smulₛₗ,map_smul]; rfl }
  obtain ⟨h,hh⟩ := projective_lifting_property f₀ g₀ hf
  let h₀ : X →ₛₗ[φ] M :=
    { toFun := h, map_add' := map_add h, map_smul' := fun t x => map_smul h t x }
  refine ⟨extend k S j h₀,space_ext k S j fun x => ?_⟩
  rw [comp_apply,extend_base]
  exact LinearMap.congr_fun hh x

end Divisibility.InvariantHomology.Outside
