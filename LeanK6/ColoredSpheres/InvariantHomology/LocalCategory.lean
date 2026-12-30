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
The category of finite-dimensional local modules and its equivalence with vector spaces.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.Equivalence
public import Mathlib.Algebra.Category.FGModuleCat.Basic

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

open CategoryTheory
universe w
variable {A : Type w} [Ring A] [Algebra k A]
  {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}

/-- Local right A-modules in the category of finite-dimensional representations. -/
structure LocalModule (ρ : J →ₐ[k] Module.End k A) (T : Crossing k J) where
  obj : FGModuleCat.{w} k
  rep : J →ₐ[k] Module.End k obj
  M : RightAction ρ rep
  isLocal : M.Local T

namespace LocalModule

instance : Category (LocalModule ρ T) where
  Hom X Y := X.M.Hom Y.M
  id _ := ⟨LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩
  comp f g := ⟨g.val.comp f.val,RightAction.comp_mem _ _ _ g.property f.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem hom_ext {X Y : LocalModule ρ T} {f g : X ⟶ Y}
    (h : ∀ x : X.obj, (show X.M.Hom Y.M from f).val x = (show X.M.Hom Y.M from g).val x) :
    f = g :=
  Subtype.ext (LinearMap.ext h)

/-- The functor U ↦ Uᴶ. -/
def invariants : LocalModule ρ T ⥤ FGModuleCat.{w} k where
  obj X := FGModuleCat.of k (invSpace X.rep)
  map {X Y} f := FGModuleCat.ofHom (X.M.restrict Y.M f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [Module.Finite k A] (H : ConnectedEtale ρ T)

/-- The functor V ↦ V ⊗ A. -/
def induction : FGModuleCat.{w} k ⥤ LocalModule ρ T where
  obj V := ⟨FGModuleCat.of k (V ⊗[k] A),RightAction.freeRep ρ V,
    RightAction.free H V,RightAction.free_local H V⟩
  map f := RightAction.freeMap H f.hom.hom
  map_id V := Subtype.ext (LinearMap.rTensor_id A V)
  map_comp f g := Subtype.ext (LinearMap.rTensor_comp A g.hom.hom f.hom.hom)

variable [CharZero k] [Nontrivial A] [Module.Finite k J] [IsSemisimpleRing J]

def unitIso : 𝟭 (FGModuleCat.{w} k) ≅ induction H ⋙ invariants :=
  NatIso.ofComponents (fun W => (RightAction.freeUnitEquiv H W).toFGModuleCatIso)
    (fun f => FGModuleCat.hom_ext <| LinearMap.ext fun x =>
      (RightAction.freeUnit_natural H f.hom.hom x).symm)

variable [IsAlgClosed k]
  (hs : Function.Involutive (antipode k (A:=J)))
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

def counitAt (X : LocalModule ρ T) : (invariants ⋙ induction H).obj X ≅ X where
  hom := ⟨X.M.evaluation,X.M.evaluation_mem H⟩
  inv := ⟨(X.M.evalEquiv H hs ht maximal X.isLocal).symm.toLinearMap,
    RightAction.inverse_mem _ _ _ (X.M.evaluation_mem H)⟩
  hom_inv_id := hom_ext fun x => (X.M.evalEquiv H hs ht maximal X.isLocal).symm_apply_apply x
  inv_hom_id := hom_ext fun x => (X.M.evalEquiv H hs ht maximal X.isLocal).apply_symm_apply x

def counitIso : invariants ⋙ induction H ≅ 𝟭 (LocalModule ρ T) :=
  NatIso.ofComponents (counitAt H hs ht maximal) (fun {X Y} f =>
    hom_ext fun x => (X.M.natural Y.M f x).symm)

/-- The category of local modules over a maximal connected étale algebra
is equivalent to finite-dimensional vector spaces, with explicit inverse functors. -/
def equivalence : FGModuleCat.{w} k ≌ LocalModule ρ T where
  functor := induction H
  inverse := invariants
  unitIso := unitIso H
  counitIso := counitIso H hs ht maximal
  functor_unitIso_comp _ := hom_ext fun x => RightAction.free_triangle H x

end LocalModule
end Divisibility.InvariantHomology
