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
The same faithful word supplies both exterior factors, including in dimension one.
-/
module
public import LeanK6.Divisibility.TraceEstimates.Trace
public import LeanK6.Divisibility.ProductCategories.RepBlocks
public import LeanK6.Divisibility.DiagonalObject.RDGoal

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.TraceBounds LeanK6.TraceBounds.Center
open LeanK6.TraceBounds.External LeanK6.TraceBounds.Stage
open LeanK6.PartialTrace LeanK6.TracePairing LeanK6.LocalBridge
open scoped Kronecker TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {d : Fin n → ℕ}

variable {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))

/-- The specified word in the centre and the multiplicities in its image. -/
structure WordCoordinates where
  V : Tag b hb
  m : Fin n → ℕ
  e : V.V ≃ Coord d m
  mat : ∀ z i j, V.act.mat z i j = rho (Local p) m z (e i) (e j)
  diag : ∀ z i j k l, ((V.contra hs).prod V).act.mat z (i,j) (k,l) =
    uAction m (read b) z (e i,e j) (e k,e l)

structure DominantWord extends WordCoordinates (hb:=hb) hs where
  covers : ∀ J, 0 < m J

/-- The restriction of a faithful word contains every simple.
The specified pair labels work even if the two factors coincide. -/
theorem dominant_word [∀ i, NeZero (d i)] :
    Nonempty (DominantWord (hb:=hb) hs) := by
  obtain ⟨f⟩ := Center.frame b hb hs
  refine ⟨⟨⟨Stage.WordFrame.tag f,f.m,Equiv.refl _,?_,?_⟩,f.covers⟩⟩
  · intro z i j
    exact congrFun (congrFun (congrFun f.mat z) i) j
  · intro z i j k l
    exact congrFun (congrFun (congrFun (Stage.WordFrame.diag_mat f) z) (i,j)) (k,l)

section
open CategoryTheory LeanK6.Statements.Fusion ProductCenter.RepBlocks

local notation "K" => Local p
variable [∀ i, NeZero (d i)]

theorem detects_simple (J : Fin n) (Y : RepCat K H)
    (g : Retract (standard b hb J) Y) : Y.ρ (b ⟨J,0,0⟩) ≠ 0 := by
  intro h
  have k := RepCat.maps g.i (b ⟨J,0,0⟩)
  have t := congrArg RepCat.mat g.retract
  rw [RepCat.mat_comp,RepCat.mat_id] at t
  have e := congrArg (RepCat.mat g.r * ·) k
  rw [h,Matrix.zero_mul,Matrix.mul_zero,← Matrix.mul_assoc,t,Matrix.one_mul] at e
  have entry := congrFun (congrFun e (0 : Fin (d J))) (0 : Fin (d J))
  rw [standard_entry,ite_eq_left rfl] at entry
  exact zero_ne_one entry

theorem in_coordinates (U : Letter.{0} (matrixTable d) (read b)) :
    ∃ f : WordCoordinates (hb:=hb) hs, Nonempty (Simple.Iso U f.V.obj) ∧
      ∀ j, U.R.mat ⟨j,0,0⟩ ≠ 0 → 0 < f.m j := by
  obtain ⟨l,d',_,e,z,γ⟩ := Block.split.{0} b hb hs
  let G := Block.gens (splitBasis e) (split_fits e) (universal (matrixTable d) (read b))
  obtain ⟨A,hA,hB⟩ := γ.objects U.R U.A U.compatible
  let D := fun j => cut _ (U.R.pieces.idem j)
  let a := conjugate U.R D A
  let W : Letter.{0} (matrixTable d) (read b) :=
    ⟨Coord d (mult U.R D),G.action a,G.coaction a,G.compatible a⟩
  let t : Tag b hb := ⟨W,.atom _⟩
  have mat : W.R.mat = rho K (mult U.R D) := by
    change (G.action (conjugate U.R D A)).mat = _
    rw [restriction,hA]
    exact funext (sandwich U.R D)
  have hdiag : ((t.contra hs).prod t).act.mat = uAction (mult U.R D) (read b) := by
    have am {V : Type} [Fintype V] [DecidableEq V]
        {R S : Action (matrixTable d) K V} (h : R.mat = S.mat) : R = S := by
      cases R; cases S; congr
    have he : W.R = actionOnBlocks K d (mult U.R D) := am mat
    change ((dual b hb W.R).tensor (read_valid b hb) W.R).mat = _
    rw [he]
    exact word_eq b hb _

  refine ⟨⟨t,mult U.R D,Equiv.refl _,?_,?_⟩,?_,pos U.R D⟩
  · intro z i j
    exact congrFun (congrFun (congrFun mat z) i) j
  · intro z i j k r
    exact congrFun (congrFun (congrFun hdiag z) (i,j)) (k,r)
  · have hleave : leave U.R D ∈ Maps U W := by
      have hm : ∀ j, leave U.R D * A.mat j = a.mat j * leave U.R D := by
        intro j
        change _ = leave U.R D * A.mat j * enter U.R D * leave U.R D
        rw [Matrix.mul_assoc,enter_leave,Matrix.mul_one]
      obtain ⟨r,s⟩ := (γ.maps A a _).mp hm
      rw [hA] at r
      rw [hB] at s
      exact ⟨r,s⟩
    exact ⟨⟨_,_,hleave,maps_inverse hleave (enter_leave U.R D) (leave_enter U.R D),
      leave_enter U.R D,enter_leave U.R D⟩⟩

include hs in
theorem exists_word_meeting (J : Fin n) :
    ∃ V : Tag b hb, V.act.mat ⟨J,0,0⟩ ≠ 0 := by
  obtain ⟨X,⟨r⟩⟩ := General.dominant b hb hs (algebraEquivalence b hb) (standard b hb J)
  exact ⟨⟨letterOf b hb X,.atom _⟩,detects_simple (hb:=hb) J X.1 r⟩

end

end LeanK6.Divisibility
