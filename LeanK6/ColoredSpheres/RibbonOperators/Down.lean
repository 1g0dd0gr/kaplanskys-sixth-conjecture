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

public import LeanK6.ColoredSpheres.RibbonOperators.Resolution
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Naturality of the monodromy expression on the fiber and its quotient -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Channel
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal
variable {A : Type*} [Ring A] [Algebra k A] (ρ : J →ₐ[k] Module.End k A)
  (T : Crossing k J)
local notation "S" => antipode k (A:=J)

variable {F : Type*} [Ring F] [Algebra k F] (σ : J →ₐ[k] Module.End k F)
  (q : F →ₐ[k] A) (hq : Function.Surjective q)
  (he : Equivariant σ ρ q.toLinearMap)

def down (J : Type*) [Ring J] [Algebra k J] : J ⊗[k] F →ₐ[k] J ⊗[k] A :=
  Algebra.TensorProduct.map (AlgHom.id k J) q

theorem down_apply (g : J) (x : F) : down q J (g ⊗ₜ[k] x) = g ⊗ₜ[k] q x := rfl

include he in
theorem down_frame (x y : F) :
    down q J (frame σ T x y) = frame ρ T (q x) (q y) := by
  have hh (g : J) : q (σ g x) = ρ g (q x) := he g x
  simp only [frame,map_sum,down_apply,map_mul q,hh]

include he in
theorem down_test (u : J) (x y : F) :
    down q J (test σ u x y) = test ρ u (q x) (q y) := by
  have hh (g : J) : q (σ g x) = ρ g (q x) := he g x
  simp only [test,map_sum,down_apply,map_mul q,hh]

include hq he in
theorem down_square (w : J ⊗[k] F) (hw : down q J w = 0)
    {x : F} (hx : q x = 0) :
    probe σ w x ∈ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom := by
  let l := q.toLinearMap
  have hh : l.lTensor J w = 0 := hw
  obtain ⟨z,rfl⟩ := (lTensor_exact J
    (LinearMap.exact_subtype_ker_map l) (show Function.Surjective l from hq) w).mp hh
  clear hw hh
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    rw [map_add,map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hz hw
  | tmul g y =>
    rw [LinearMap.lTensor_tmul,probe_apply]
    apply Ideal.mul_mem_mul _ y.property
    change q (σ g x) = 0
    exact (show q (σ g x) = ρ g (q x) from he g x).trans (by rw [hx,map_zero])

end Channel
end LeanK6.ColoredSpheres.Braid


