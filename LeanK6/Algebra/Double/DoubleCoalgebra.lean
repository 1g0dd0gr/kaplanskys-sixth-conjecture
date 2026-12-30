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

public import LeanK6.Algebra.Double.Assembly
public import LeanK6.Algebra.Double.Leg
public import LeanK6.Algebra.Double.Semisimple

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Semisimplicity of the left-left double

The only involutivity hypothesis is on H. First equip the independent
finite presentation with its coproduct, counit and antipode, then apply
the regular-trace theorem for involutive Hopf algebras.
-/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField LeanK6.TraceBounds
open scoped TensorProduct
variable {K H ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Ring H] [HopfAlgebra K H] (b : Basis ι K H) {t : Table ι} (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

namespace DoubleOperations
local notation "B" => Presented t (read b)
local notation "P" => universal t (read b)
variable {J : Type*} [Fintype J] [DecidableEq J]

def delta (hb : Fits b t) (c : Basis J K B) : B →ₐ[K] B ⊗[K] B :=
  (Pair.tensor b hb P c).lift

def eps (hb : Fits b t) : B →ₐ[K] K := (Pair.trivial b hb).lift

def mirror (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (c : Basis J K B) : B →ₐ[K] Bᵐᵒᵖ :=
  (Pair.opposite b hb hs P c).lift

def anti (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (c : Basis J K B) : B →ₗ[K] B :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp (mirror (J:=J) b hb hs c).toLinearMap

omit [DecidableEq ι] in
theorem anti_mul (c : Basis J K B) (a d : B) : anti (J:=J) b hb hs c (a*d) = anti (J:=J) b hb hs c d * anti (J:=J) b hb hs c a := by
  change MulOpposite.unop (mirror (J:=J) b hb hs c (a*d)) = _
  rw [map_mul]
  rfl

omit [DecidableEq ι] in
theorem anti_one (c : Basis J K B) : anti (J:=J) b hb hs c 1 = 1 := by
  change MulOpposite.unop (mirror (J:=J) b hb hs c 1) = _
  rw [map_one]
  rfl

theorem r_model (c : Basis J K B) :
    Leg.Model (baseLeg t (read b)) (delta (J:=J) b hb c) (eps b hb) (anti (J:=J) b hb hs c) (genR t (read b)) := by
  refine ⟨(P).mul,(P).unit,?_,?_,?_⟩
  · intro i; exact (Pair.tensor b hb P c).liftR i
  · intro i; exact (Pair.trivial b hb).liftR i
  · intro i; exact congrArg MulOpposite.unop ((Pair.opposite b hb hs P c).liftR i)

theorem a_model (c : Basis J K B) :
    Leg.Model (dualLeg t (read b)) (delta (J:=J) b hb c) (eps b hb) (anti (J:=J) b hb hs c) (genA t (read b)) := by
  refine ⟨fun i j => (P).co j i,(P).counital,?_,?_,?_⟩
  · intro i; exact (Pair.tensor b hb P c).liftA i
  · intro i; exact (Pair.trivial b hb).liftA i
  · intro i; exact congrArg MulOpposite.unop ((Pair.opposite b hb hs P c).liftA i)

omit [DecidableEq ι] in
theorem generates : Leg.Generates K (genR t (read b)) (genA t (read b)) where
  induct := fun {_} => Double.induction

def hopf (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (c : Basis J K B) : HopfAlgebra K B :=
  hopfOfLaws _ _ _ (Leg.laws (generates b) (r_model b hb hs c) (a_model b hb hs c)
    (baseLeg_laws b hb hs) (dualLeg_laws b hb hs) (anti_mul b hb hs c) (anti_one b hb hs c))

theorem square (c : Basis J K B) :
    letI := hopf b hb hs c
    Function.Involutive (HopfAlgebra.antipode K (A := B)) :=
  Leg.involutive (generates b) (r_model b hb hs c) (a_model b hb hs c)
    (baseLeg_laws b hb hs) (dualLeg_laws b hb hs) (anti_mul b hb hs c) (anti_one b hb hs c)

include hb hs in
theorem semisimple [CharZero K] : IsSemisimpleRing B := by
  haveI := finite_presented hb
  let c := Module.finBasis K B
  letI := hopf b hb hs c
  exact @semisimple_of_involutive K B _ _ (hopf b hb hs c) _ (finite_presented hb) (square b hb hs c)

end DoubleOperations
end LeanK6.Power.Half.Double
