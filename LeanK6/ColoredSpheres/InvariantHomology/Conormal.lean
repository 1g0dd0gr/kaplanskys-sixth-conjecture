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
The representation of J on K/K² for the kernel K of an equivariant algebra map.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Monodromy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Conormal
variable {F A : Type*} [Ring F] [Algebra k F] [Ring A] [Algebra k A]
  {σ : J →ₐ[k] Module.End k F} {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}
  (q : F →ₐ[k] A)

abbrev K := LinearMap.ker q.toLinearMap
abbrev I := RingHom.ker q.toRingHom

/-- Regard K² as a k-subspace of K. -/
def square : Submodule k (K q) :=
  ((I q * I q).restrictScalars k).comap (K q).subtype

/-- The first layer of the kernel. -/
abbrev Space := (K q) ⧸ square q
abbrev cls : K q →ₗ[k] Space q := (square q).mkQ

theorem cls_zero {x : K q} :
    cls q x = 0 ↔ x.val ∈ I q * I q := Submodule.Quotient.mk_eq_zero (square q)

theorem cls_eq {x y : K q} :
    cls q x = cls q y ↔ x.val - y.val ∈ I q * I q := Submodule.Quotient.eq (square q)

variable (he : Equivariant σ ρ q.toLinearMap) (hm : MultActionCompat σ)

include he in
theorem stable (g : J) {x : F} (hx : x ∈ I q) : σ g x ∈ I q := by
  change q x = 0 at hx
  change q (σ g x) = 0
  exact (he g x).trans (by change ρ g (q x) = 0; rw [hx,map_zero])

/-- The action restricted to the kernel. -/
def inside (g : J) : Module.End k (K q) :=
  ((σ g).comp (K q).subtype).codRestrict _ (fun x => stable q he g x.property)

theorem inside_val (g : J) (x : K q) :
    (inside q he g x).val = σ g x.val := rfl

include he hm in
theorem square_stable (g : J) {x : F} (hx : x ∈ I q * I q) :
    σ g x ∈ I q * I q := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [hm]
    exact Submodule.sum_mem _ fun _ _ =>
      Ideal.mul_mem_mul (stable q he _ ha) (stable q he _ hb)
  · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

def operate (g : J) : Module.End k (Space q) :=
  (square q).mapQ (square q) (inside q he g)
    (fun x hx => square_stable q he hm g (x:=x.val) hx)

theorem operate_cls (g : J) (x : K q) :
    operate q he hm g (cls q x) = cls q (inside q he g x) := rfl

theorem operate_ext {f g : Module.End k (Space q)}
    (h : ∀ x, f (cls q x) = g (cls q x)) : f = g := by
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := (square q).mkQ_surjective u
  exact h x

/-- The J-representation on K/K². -/
def rep : J →ₐ[k] Module.End k (Space q) where
  toFun := operate q he hm
  map_zero' := by
    apply operate_ext
    intro x
    rw [operate_cls,LinearMap.zero_apply,← map_zero (cls q)]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [inside_val,map_zero,LinearMap.zero_apply]; rfl)
  map_add' g h := by
    apply operate_ext
    intro x
    rw [LinearMap.add_apply,operate_cls,operate_cls,operate_cls,← map_add]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [inside_val,map_add,LinearMap.add_apply]; rfl)
  map_one' := by
    apply operate_ext
    intro x
    rw [operate_cls,one_apply_eq_self]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [inside_val,map_one,one_apply_eq_self])
  map_mul' g h := by
    apply operate_ext
    intro x
    rw [mul_apply_eq_comp,operate_cls,operate_cls,operate_cls]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [inside_val,map_mul,mul_apply_eq_comp]; rfl)
  commutes' r := by
    apply operate_ext
    intro x
    rw [operate_cls]
    change cls q _ = r • cls q x
    rw [← map_smul]
    apply congrArg (cls q)
    exact Subtype.ext (by rw [inside_val,σ.commutes,Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply,one_apply_eq_self]; rfl)

theorem rep_cls (g : J) (x : K q) :
    rep q he hm g (cls q x) = cls q (inside q he g x) := rfl

end Conormal
end Divisibility.InvariantHomology
