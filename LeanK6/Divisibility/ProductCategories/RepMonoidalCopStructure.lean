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
public import LeanK6.Divisibility.ProductCategories.RepMonoidalCop

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open LeanK6.Ultra
open LeanK6.GroundField Module LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Statements.Fusion LeanK6.TraceBounds.External General
open scoped TensorProduct Kronecker

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Copposite
open MonoidalOpposite

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

local notation "𝒞" => RepCat K H
local notation "J" => hopf b hb hs
local notation "𝓓" => Reps b hb hs
local notation "F" => forward b hb hs
local notation "Q" => equiv b hb hs

theorem structure_eq :
    (J).comul = (TensorProduct.comm K H H).toLinearMap.comp Coalgebra.comul ∧
    (J).counit = Coalgebra.counit ∧
    (J).antipode = HopfAlgebra.antipode K := by
  refine ⟨?_, ?_, ?_⟩
  · apply b.ext
    intro i
    apply (b.tensorProduct b).ext_elem
    rintro ⟨a,c⟩
    have h : (b.tensorProduct b).repr ((J).comul (b i)) (a,c) =
        (b.tensorProduct b).repr (Coalgebra.comul (b i)) (c,a) :=
      congrFun (read_hopf b hb hs) (.inl (i,a,c))
    refine h.trans ?_
    change _ = (b.tensorProduct b).repr (TensorProduct.comm K H H (Coalgebra.comul (b i))) (a,c)
    induction Coalgebra.comul (R := K) (b i) using TensorProduct.inductionOn with
    | tmul x y =>
      rw [TensorProduct.comm_tmul, Basis.tensorProduct_repr_tmul_apply,
        Basis.tensorProduct_repr_tmul_apply]
      exact mul_comm _ _
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  · apply b.ext
    intro i
    exact congrFun (read_hopf b hb hs) (.inr (.inl i))
  · apply b.ext
    intro i
    apply b.ext_elem
    intro a
    exact congrFun (read_hopf b hb hs) (.inr (.inr (i,a)))

end Copposite

end LeanK6.Divisibility.ProductCenter
end
