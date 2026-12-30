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

public import LeanK6.LinkInvariants.RibbonTangles.Standard
public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-!
# Structural morphisms for every concrete word in the center (§5.2)

Use the two sets of generators of the presented double to identify the morphisms with
the intertwiners of its representations. In particular, the inverse crossing uses the
inverse braiding, and a dual is the dual representation, including when a chosen
simple is self-dual.
-/
public section
noncomputable section
namespace LeanK6.AllWords

open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ribbon LeanK6.IntegralTensors.RegularMeridian
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 5400
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5100

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    (b : Basis ι K H) (hb : Fits b t)
    (s : Function.Involutive (HopfAlgebra.antipode K (A := H)))

theorem legal_of_realization {J : Type} [Ring J] [HopfAlgebra K J]
    (r : Realization t (read b) J) : Simple.Legal b hb s := by
  intro U V u v f h
  rw [r.maps]
  change Rep.Hom (r.act U) (r.act V) f
  cases h with
  | ident => exact Rep.identity _
  | @inc n W _ i =>
    rw [r.act_sum]
    exact Rep.inc (fun j => r.act (W j)) i
  | @proj n W _ i =>
    rw [r.act_sum]
    exact Rep.proj (fun j => r.act (W j)) i
  | @assoc X Y Z _ _ _ =>
    simp only [r.act_tensor]
    exact Rep.assoc (r.act X) (r.act Y) (r.act Z)
  | @assocInv X Y Z _ _ _ =>
    simp only [r.act_tensor]
    exact Rep.invert _ _ _ (Rep.assoc (r.act X) (r.act Y) (r.act Z))
  | @lunit X _ =>
    rw [r.act_tensor,r.act_empty]
    exact Rep.left _
  | @lunitInv X _ =>
    rw [r.act_tensor,r.act_empty]
    exact Rep.invert _ _ _ (Rep.left _)
  | @runit X _ =>
    rw [r.act_tensor,r.act_empty]
    exact Rep.right _
  | @runitInv X _ =>
    rw [r.act_tensor,r.act_empty]
    exact Rep.invert _ _ _ (Rep.right _)
  | dunit =>
    rw [r.act_contra,r.act_empty]
    change Rep.Hom (Rep.dual (Rep.unit K J)) (Rep.unit K J) 1
    rw [Rep.dunit]
    exact Rep.identity _
  | dunitInv =>
    rw [r.act_contra,r.act_empty]
    change Rep.Hom (Rep.unit K J) (Rep.dual (Rep.unit K J)) 1
    rw [Rep.dunit]
    exact Rep.identity _
  | @reverse X Y _ _ =>
    simp only [r.act_tensor,r.act_contra]
    exact Rep.reverse (r.act X) (r.act Y)
  | @reverseInv X Y _ _ =>
    simp only [r.act_tensor,r.act_contra]
    exact Rep.invert _ _ _ (Rep.reverse (r.act X) (r.act Y))
  | @pivot X _ | @pivotInv X _ =>
    simp only [r.act_contra,Rep.double _ r.invol]
    exact Rep.identity _
  | @braid X Y _ _ =>
    rw [r.act_tensor,r.act_tensor,← r.crossing]
    exact Rep.crosses r.T (r.act X) (r.act Y)
  | @unbraid X Y _ _ =>
    rw [r.act_tensor,r.act_tensor,← r.reverse_crossing hb X Y s]
    exact Rep.crosses (r.T.reverse r.invol) (r.act Y) (r.act X)
  | @cup X _ =>
    rw [r.act_empty,r.act_tensor,r.act_contra]
    exact Rep.cup (r.act X) r.invol
  | @cupLeft X _ =>
    rw [r.act_empty,r.act_tensor,r.act_contra]
    exact Rep.cupLeft (r.act X) r.invol
  | @capLeft X _ =>
    rw [r.act_empty,r.act_tensor,r.act_contra]
    exact Rep.capLeft (r.act X)
  | @cap X _ =>
    rw [r.act_empty,r.act_tensor,r.act_contra]
    exact Rep.cap (r.act X) r.invol

/-- The canonical double supplies all the intertwiners required for simple
word norms over either of the two local fields. -/
theorem legal : Simple.Legal b hb s := by
  have : Module.Finite K (Presented t (read b)) := finite_presented hb
  let c := Module.finBasis K (Presented t (read b))
  let := DoubleOperations.hopf b hb s c
  intro X Y u v f hf
  exact legal_of_realization b hb s (standard b hb s c) hf

end LeanK6.AllWords
