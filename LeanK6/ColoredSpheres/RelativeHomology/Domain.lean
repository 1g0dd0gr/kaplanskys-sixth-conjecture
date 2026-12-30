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

public import LeanK6.ColoredSpheres.RelativeHomology.Block

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Descent through the disk maps slot by slot. -/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid
variable (T : LeanK6.ColoredSpheres.Braid.Crossing k J)
variable {E A C D : Type*} [AddCommGroup E] [Module k E] [AddCommGroup A] [Module k A]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  (e : J →ₐ[k] Module.End k E) (a : J →ₐ[k] Module.End k A)
  (b : J →ₐ[k] Module.End k C) (c : J →ₐ[k] Module.End k D)
  (f : E →ₗ[k] B) (g : A →ₗ[k] B) (h : C →ₗ[k] B) (j : D →ₗ[k] B)
  (hf : Equivariant e τ f) (hg : Equivariant a τ g)
  (hh : Equivariant b τ h) (hj : Equivariant c τ j)
variable {G X : Type*} [Group G] [AddCommGroup X] [Module k X]
  (ρ : G →* Module.End k X) (γ : Bool → G)
  (u : X →ₗ[k] invSpace (pair e (pair a (pair b c))))
  (hu : ∀ i x, (u (ρ (γ i) x)).val = sourceTurn T e a b i (u x).val)

def castBlock : X →ₗ[k] Payload k B 3 :=
  (cast4 f g h j).comp ((invSpace _).subtype.comp u)

include hf hg hh hj in
theorem castBlock_inv (x : X) :
    castBlock e a b c f g h j u x ∈ invSpace (tensorAct τ 3) := by
  intro l
  change tensorAct τ 3 l (cast4 f g h j (u x).val) =
    counit (R:=k) l • cast4 f g h j (u x).val
  rw [← cast4_equiv τ e a b c f g h j hf hg hh hj l (u x).val,
    (u x).property l,map_smul]

include hf hg hh hu in
theorem castBlock_turn (i : Bool) (x : X) :
    castBlock e a b c f g h j u (ρ (γ i) x) =
      actAt τ T i (castBlock e a b c f g h j u x) := by
  change cast4 f g h j (u (ρ (γ i) x)).val = actAt τ T i (cast4 f g h j (u x).val)
  rw [hu]
  exact cast4_turn τ T e a b f g h j hf hg hh i (u x).val

theorem cast4_mem (W : Submodule k (Payload k B 3))
    (hw : ∀ x y z w, f x ⊗ₜ[k] (g y ⊗ₜ[k] (h z ⊗ₜ[k] j w)) ∈ W)
    (z : E ⊗[k] (A ⊗[k] (C ⊗[k] D))) : cast4 f g h j z ∈ W := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
  | tmul x y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [TensorProduct.tmul_add,map_add]; exact W.add_mem hy hz
    | tmul y z =>
      induction z using TensorProduct.inductionOn with
      | add z w hz hw' =>
        rw [TensorProduct.tmul_add,TensorProduct.tmul_add,map_add]
        exact W.add_mem hz hw'
      | tmul z w => rw [cast4_pure]; exact hw _ _ _ _

theorem castBlock_mem (W : Submodule k (Payload k B 3))
    (hw : ∀ x y z w, f x ⊗ₜ[k] (g y ⊗ₜ[k] (h z ⊗ₜ[k] j w)) ∈ W)
    (x : X) : castBlock e a b c f g h j u x ∈ W :=
  cast4_mem f g h j W hw (u x).val

end LeanK6.PeriodMaps.Unpack

