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

public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityDescent
public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityProjection
public import LeanK6.Moduli.UniversalCurve.Fibers.FiberConnected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 1300
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.Velocity

open Universal ProjectiveLine Components Geometry

variable {K : Type} [Field K] [Algebra ℂ K]
variable {m : ℕ} (hm : 2 ≤ m) (d : Data m K) (D : Distance m)

variable (v : Velocity (K:=K) (A:=Geometry.curve hm d) (FamilyOf.projectTo (X:=spec K) hm d D.ne))

abbrev matchesCentral (u : space (spec K) ⟶ Geometry.curve hm d) : Prop :=
  v.Agrees (central hm d D) (central_id hm d D) u

theorem agrees_central (x : PLine K) :
    matchesCentral hm d D v (Geometry.constant x ≫ branch hm d (median d D)) :=
  v.agrees_on (central hm d D) (central_id hm d D) (branch hm d (median d D))
    (back_to_central hm d D) x

theorem agrees_branch [Infinite K] (V : Vtx d) (x y : PLine K) :
    matchesCentral hm d D v (Geometry.constant x ≫ branch hm d V) → matchesCentral hm d D v (Geometry.constant y ≫ branch hm d V) := by
  by_cases h : V = median d D
  · subst V
    exact fun _ => agrees_central hm d D v y
  exact v.agrees_collapsed (central hm d D) (central_id hm d D) (branch hm d V)
    (projects_constant hm d D V h) x y

theorem agrees_tree [Infinite K] (V : Vtx d) (z : PLine K) :
    matchesCentral hm d D v (Geometry.constant z ≫ branch hm d V) := by
  let Q (W : Vtx d) := ∀ x : PLine K, matchesCentral hm d D v (Geometry.constant x ≫ branch hm d W)
  have step (N : Edge d) : Q N.val ↔ Q (upper d N) := by
    constructor
    · intro h y
      apply agrees_branch hm d D v _ (PLine.affine (attaching d N)) y
      rw [← node_agreement hm d N]
      exact h _
    intro h y
    apply agrees_branch hm d D v _ PLine.infinity y
    rw [node_agreement hm d N]
    exact h _
  let R := (Data.Field.reconstruct d).top hm
  have eq := descends hm d (fun W => Q W ↔ Q R) Iff.rfl
    (fun N h => (step N).trans h)
  exact (eq V).mpr ((eq (median d D)).mp (agrees_central hm d D v)) z

theorem agrees_at [IsAlgClosed K] (u : space (spec K) ⟶ Geometry.curve hm d)
    (b : Bool) (z : K) (h : u ≫ (FamilyOf.projectTo (X:=spec K) hm d D.ne) = Geometry.constant (Universal.parameter b z)) :
    v.atPoint u b z h = v.onSection (central hm d D) (central_id hm d D) b z := by
  have e : u ≫ Geometry.π hm d = send (𝟙 (spec K)) := by
    rw [Geometry.π,← FamilyOf.project_base (X:=spec K) hm d D.ne,← Category.assoc,h]
    exact (ofPair (𝟙 (spec K)) (Universal.parameter b z)).property
  obtain ⟨V,w,k⟩ := through_branch hm d ⟨u,e⟩
  have t : matchesCentral hm d D v u := by
    change u = _ at k
    rw [k]
    exact agrees_tree hm d D v V w
  exact t b z h

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
