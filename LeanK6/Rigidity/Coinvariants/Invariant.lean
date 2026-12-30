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

public import LeanK6.Rigidity.Coinvariants.Tensor

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {a : J →ₐ[ℂ] End ℂ X} {b : J →ₐ[ℂ] End ℂ Y} {q : X →ₗ[ℂ] Y} {B : Label ℂ J}

namespace Factor

variable (F : Factor a b q B) (s : BoundaryRigidity.Disks.SectionOf a b q)

def quotient : invSpace a →ₗ[ℂ] invSpace B.act := onInv _ _ _ F.first

def split : invSpace B.act →ₗ[ℂ] invSpace a :=
  onInv _ _ (s.back.comp F.into) (by
    intro g x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,F.last,s.eqv])

theorem split_eq (x : invSpace B.act) : F.quotient (F.split s x) = x := by
  apply Subtype.ext
  apply F.inj
  change F.into (F.π (s.back (F.into x.val))) = F.into x.val
  obtain ⟨y,h⟩ := F.surj x.val
  rw [F.value,← h,F.value,s.pass]

theorem section_value (x : invSpace B.act) :
    q (F.split s x).val = F.into x.val :=
  (F.value _).symm.trans (congrArg (fun z => F.into z.val) (F.split_eq s x))

def identify : invSpace B.act ≃ₗ[ℂ] LinearMap.range (q.comp (invSpace a).subtype) where
  toFun x := ⟨F.into x.val,F.split s x,F.section_value s x⟩
  invFun y := F.quotient (s.onInvariants (fun g x => by
    rw [← F.value,F.first,F.last,F.value]) y)
  left_inv x := by
    apply Subtype.ext
    apply F.inj
    change F.into (F.π (s.back (F.into x.val))) = F.into x.val
    obtain ⟨y,h⟩ := F.surj x.val
    rw [F.value,← h,F.value,s.pass]
  right_inv y := by
    apply Subtype.ext
    change F.into (F.π (s.back y.val)) = y.val
    obtain ⟨_,x,rfl⟩ := y
    rw [F.value]
    exact s.pass x.val
  map_add' x y := Subtype.ext (map_add F.into x.val y.val)
  map_smul' c x := Subtype.ext (map_smul F.into c x.val)

theorem identifies (x : invSpace a) :
    F.identify s (F.quotient x) = (q.comp (invSpace a).subtype).rangeRestrict x :=
  Subtype.ext (F.value x.val)

end Factor

variable (m : ℕ) (i : (pieces C T m).index)

abbrev H := invSpace ((multiAction C T m).src i)

abbrev Hbar := invSpace (factors C T m i).act

abbrev p : H C T m i →ₗ[ℂ] Hbar C T m i := (many C T m i).quotient

variable [IsSemisimpleRing J]

def sectionMap : Hbar C T m i →ₗ[ℂ] H C T m i :=
  (many C T m i).split (BoundaryRigidity.Disks.combine C T m i)

theorem section_right (x : Hbar C T m i) :
    p C T m i (sectionMap C T m i x) = x :=
  (many C T m i).split_eq (BoundaryRigidity.Disks.combine C T m i) x

def equivalence : Hbar C T m i ≃ₗ[ℂ] LinearMap.range (quotientMap C T m i) :=
  (many C T m i).identify (BoundaryRigidity.Disks.combine C T m i)

theorem equivalence_p (x : H C T m i) :
    equivalence C T m i (p C T m i x) = (quotientMap C T m i).rangeRestrict x :=
  (many C T m i).identifies _ x

end LeanK6.Divisibility.Coinvariants
end
