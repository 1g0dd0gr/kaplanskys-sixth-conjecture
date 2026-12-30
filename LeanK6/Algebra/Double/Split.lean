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

public import LeanK6.Algebra.Double.LiftBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A concrete split double, with a single basis for all structural maps
-/
noncomputable section
namespace LeanK6.Power.Half.Double.Block
open Module LeanK6.GroundField LeanK6.TraceBounds
universe v
variable {K ι J : Type*} [Field K] [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}

variable {H : Type*} [Ring H] [HopfAlgebra K H] (b : Basis ι K H)
  (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

include hb hs in
theorem realizes (u : Basis J K (Presented t (read b))) (hu : Fits u T) :
    ∃ z, Realizes.{v} (gens u hu (universal t (read b))) z := by
  let D := DoubleOperations.delta b hb u
  let E := DoubleOperations.eps b hb
  let S := DoubleOperations.anti b hb hs u
  let z := coordinates u D.toLinearMap E.toLinearMap S
  have r := DoubleOperations.r_model b hb hs u
  have a := DoubleOperations.a_model b hb hs u
  have h := Leg.laws (DoubleOperations.generates b) r a (baseLeg_laws b hb hs) (dualLeg_laws b hb hs)
    (DoubleOperations.anti_mul b hb hs u) (DoubleOperations.anti_one b hb hs u)
  refine ⟨z,(laws_iff_valid u T _ _ _ hu).mp h,?_,?_,?_,detects b hb u hu,?_,?_⟩
  · exact tensor u hu (universal t (read b)) r a
  · intro i; exact antip u r i
  · intro i; exact antip u a i
  · intro V vfin vd R A h
    exact lift u hu R A h
  · intro V W vfin vd wfin wd R A f
    exact on_generators u hu (universal t (read b)) (DoubleOperations.generates b) R A f

include hb hs in
theorem split [CharZero K] [IsAlgClosed K] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (_ : ∀ j, NeZero (d j))
      (e : Presented t (read b) ≃ₐ[K] SplitAlg K d)
      (z : Slot (BlockIx d) → K),
      Realizes.{v} (gens (splitBasis e) (split_fits e) (universal t (read b))) z := by
  haveI := finite_presented hb
  haveI := DoubleOperations.semisimple b hb hs
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K
    (Presented t (read b))
  obtain ⟨z,hz⟩ := realizes.{v} b hb hs (splitBasis e) (split_fits e)
  exact ⟨n,d,hd,e,z,hz⟩

end LeanK6.Power.Half.Double.Block
