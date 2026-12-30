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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionReparametrize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


open Models Geometry ProjectiveLine Universal
open Finset
variable {A : SchemeOver} {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

namespace Models.RationalTree

variable {G : RationalTree hm p s}
open Contraction

namespace NormalizedFrames

variable (F : G.NormalizedFrames)

theorem meet (N : G.tree.Node) :
    IsPullback (Geometry.constant PLine.infinity).left
      (Geometry.constant (PLine.affine (F.attachment N))).left (F.branch N.val).left
      (F.branch (G.tree.parent N)).left := by
  apply (G.meet N).of_iso (.refl _) ((Over.forget _).mapIso (F.iso N.val))
    ((Over.forget _).mapIso (F.iso (G.tree.parent N))) (.refl _)
  · rw [Iso.refl_hom,Category.id_comp]
    exact congrArg (fun f : space (spec K) ⟶ line (spec K) => f.left)
      ((at_constant (F.change N.val) PLine.infinity).trans
        (congrArg Geometry.constant (F.fixed N)))
  · rw [Iso.refl_hom,Category.id_comp]
    exact congrArg (fun f : space (spec K) ⟶ line (spec K) => f.left)
      ((at_constant (F.change (G.tree.parent N)) (PLine.affine (G.attachment N))).trans
        (congrArg Geometry.constant (F.at_attachment N)))
  · rw [Iso.refl_hom,Category.comp_id]
    exact congrArg (fun f : line (spec K) ⟶ A => f.left)
      ((F.iso N.val).hom_inv_id_assoc (G.branch N.val)).symm
  · rw [Iso.refl_hom,Category.comp_id]
    exact congrArg (fun f : line (spec K) ⟶ A => f.left)
      ((F.iso (G.tree.parent N)).hom_inv_id_assoc (G.branch (G.tree.parent N))).symm

def marks (i : Option (Fin m)) := FractionalLinear.act (F.change (G.tree.platform hm i)) (G.marks i)

theorem marked (i : Option (Fin m)) (V : G.tree.Vertex) (z : PLine K) :
    s i = Geometry.constant z ≫ F.branch V ↔ V = G.tree.platform hm i ∧ z = F.marks i := by
  obtain ⟨w,rfl⟩ := (FractionalLinear.equiv (F.change V)).surjective z
  change s i = Geometry.constant (FractionalLinear.act (F.change V) w) ≫ F.branch V ↔
    V = G.tree.platform hm i ∧ FractionalLinear.act (F.change V) w = F.marks i
  rw [F.point,G.marked]
  exact and_congr_right (fun e => by
    subst V
    exact (FractionalLinear.equiv (F.change (G.tree.platform hm i))).injective.eq_iff.symm)

theorem special (V : G.tree.Vertex) {z : PLine K} (h : G.special V (F.change V) z) :
    flagged (T:=G.tree) F.branch s V z := by
  obtain ⟨w,hw,rfl⟩ := h
  rcases hw with ⟨i,e⟩|⟨N,e⟩
  · exact .inl ⟨i,by rw [F.point,e]⟩
  exact .inr ⟨N,by rw [F.node,F.point,e]⟩

end NormalizedFrames

end Models.RationalTree

end LeanK6.Divisibility.RootAlgebra.Ratios
end
