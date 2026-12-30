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

public import LeanK6.ColoredSpheres.RibbonOperators.Matrix
public import LeanK6.Divisibility.TensorProducts.Double
public import LeanK6.Algebra.Antipode.Involutivity
public import LeanK6.Algebra.FieldTransport
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds
open Module Coalgebra HopfAlgebra
open scoped TensorProduct Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 200000
variable {k K H ι : Type} [Field k] [Field K] [Ring H] [HopfAlgebra k H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
variable (σ : k →+* K) (a : Basis ι k H) (ha : Fits a t)

section Input
variable [Algebra k K]

abbrev input := K ⊗[k] H
def inputBasis (a : Basis ι k H) : Basis ι K (input (k:=k) (K:=K) (H:=H)) :=
  a.baseChange K

include ha in
theorem input_fits : Fits (inputBasis (K:=K) a) t := by
  constructor
  · intro i
    change (a.baseChange K).repr (1 : K ⊗[k] H) i = _
    change (a.baseChange K).repr ((1:K) ⊗ₜ[k] (1:H)) i = _
    rw [Basis.baseChange_repr_tmul]
    change a.coord i 1 • (1:K) = _
    rw [ha.1 i,Algebra.smul_def,map_natCast,mul_one]
  · intro i j k
    change (a.baseChange K).repr (a.baseChange K i * a.baseChange K j) k = _
    rw [Basis.baseChange_apply,Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,
      mul_one,Basis.baseChange_repr_tmul]
    change a.coord k (a i * a j) • (1:K) = _
    rw [ha.2 i j k,Algebra.smul_def,map_natCast,mul_one]

def inputHopf : HopfAlgebra K (input (k:=k) (K:=K) (H:=H)) :=
  hopfOfTable (inputBasis a) t (algebraMap k K ∘ read a) (input_fits (K:=K) a ha)
    ((read_valid a ha).map (algebraMap k K))

theorem input_read :
    letI := inputHopf (K:=K) a ha
    read (inputBasis (K:=K) a) = algebraMap k K ∘ read a :=
  coordinates_hopfOfTable (inputBasis (K:=K) a) t (algebraMap k K ∘ read a)
    (input_fits (K:=K) a ha) ((read_valid a ha).map (algebraMap k K))

theorem input_involutive (sa : Function.Involutive (HopfAlgebra.antipode k (A:=H))) :
    letI := inputHopf (K:=K) a ha
    Function.Involutive (HopfAlgebra.antipode K (A:=input (k:=k) (K:=K) (H:=H))) := by
  letI := inputHopf (K:=K) a ha
  apply Diagonal.involutive_of_table (inputBasis (K:=K) a)
  change Diagonal.InvolutiveTable (read (inputBasis (K:=K) a))
  rw [input_read]
  have src := AntipodeTrace.table_of_involutive a sa
  change Diagonal.InvolutiveTable (read a) at src
  intro i j
  rw [show (if i=j then (1:K) else 0) =
    algebraMap k K (if i=j then (1:k) else 0) by split <;> simp]
  simpa only [GroundField.antipode,Function.comp_apply,map_sum,map_mul] using
    congrArg (algebraMap k K) (src i j)

end Input

end LeanK6.ColoredSpheres.Braid.BuildDouble.OrdinaryChange
end
