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

public import LeanK6.LinkInvariants.Strands.Merge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

inductive Deform (U : Site D) : Pattern D → Pattern D → Prop where
  | film {P : unitInterval → Pattern D} (p : Film (fun _ => U) P) : Deform U (P 0) (P 1)
  | symm {P Q} : Deform U P Q → Deform U Q P
  | trans {P Q R} : Deform U P Q → Deform U Q R → Deform U P R

variable {A B U : Site D} {P Q R T : Pattern D}

theorem Draws.refl (f : Draws A P) : Deform A P P := .film f.still

theorem Draws.merge (f : Draws A P) (g : Draws B Q) (h : Fits A B U) :
    Draws U (P ⊔ Q) :=
  (f.still.merge g.still (Z:=fun _ : Unit => U) fun _ => h).atTime ()

theorem Draws.widen (f : Draws A P) (h : Fills A B) : Draws B P :=
  (f.still.widen (W:=fun _ : Unit => B) fun _ => h).atTime ()

theorem Draws.empty (h : Fills (fun _ => .blank) U) : Draws U ⊥ := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,Empty.elim,?_,?_⟩
  · refine ⟨fun {i} => i.elim,fun {i} => i.elim,fun p => (h p).holds_mono ?_⟩
    simp [Port.holds,reaches]
  funext c x v
  change False = _
  simp [drawing]

theorem Deform.both (h : Deform A P Q) : Draws A P ∧ Draws A Q := by
  induction h with
  | film p => exact ⟨p.atTime 0,p.atTime 1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ⟨ih.1,ik.2⟩

theorem Deform.left (h : Deform A P Q) : Draws A P := h.both.1
theorem Deform.right (h : Deform A P Q) : Draws A Q := h.both.2

theorem Deform.widen (h : Deform A P Q) (k : Fills A B) : Deform B P Q := by
  induction h with
  | film p => exact .film (p.widen fun _ => k)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Deform.pad (h : Deform A P Q) (k : Draws B R) (m : Fits A B U) :
    Deform U (P ⊔ R) (Q ⊔ R) := by
  induction h with
  | film p => exact .film (p.merge k.still fun _ => m)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Deform.merge (h : Deform A P Q) (k : Deform B R T) (m : Fits A B U) :
    Deform U (P ⊔ R) (Q ⊔ T) := by
  refine (h.pad k.left m).trans ?_
  rw [sup_comm Q,sup_comm Q]
  exact k.pad h.right (fun p => (m p).symm)

theorem Film.deform {F : unitInterval → Pattern D} (h : Film (fun _ => A) F)
    (p : F 0 = P) (q : F 1 = Q) : Deform A P Q := by rw [← p,← q]; exact .film h

end LeanK6.Divisibility.Strands
end

