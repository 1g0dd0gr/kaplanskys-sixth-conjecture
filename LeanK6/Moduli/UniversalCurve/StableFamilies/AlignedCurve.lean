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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.AlignedTree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

open ProjectiveLine Components
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K] {hm : 2 ≤ m}
variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}
variable {G : RationalTree hm p s} {d : Data m K}

namespace Alignment

variable (a : Alignment G d)
open Geometry

variable [IsAlgClosed K]

def assemble : A ⟶ Geometry.curve hm d := G.glue a.fromLine a.fromLine_compatible

def restore : Geometry.curve hm d ⟶ A :=
  (canonicalTree hm d).glue a.toLine a.toLine_compatible

omit [IsAlgClosed K] in
theorem assemble_at (V : G.tree.Vertex) :
    G.branch V ≫ a.assemble = (a.axis V).inv ≫ branch hm d (a.vertex V) :=
  G.glue_at a.fromLine a.fromLine_compatible V

theorem restore_at (V : G.tree.Vertex) :
    branch hm d (a.vertex V) ≫ a.restore = (a.axis V).hom ≫ G.branch V :=
  ((canonicalTree hm d).glue_at a.toLine a.toLine_compatible (a.vertex V)).trans (a.toLine_at _)

def iso : A ≅ Geometry.curve hm d where
  hom := a.assemble
  inv := a.restore
  hom_inv_id := by
    apply G.ext
    intro V
    rw [← Category.assoc,assemble_at,Category.assoc,restore_at,Iso.inv_hom_id_assoc,
      Category.comp_id]
  inv_hom_id := by
    apply (canonicalTree hm d).ext
    change ∀ V, branch hm d V ≫ a.restore ≫ a.assemble = branch hm d V ≫ 𝟙 _
    intro W
    obtain ⟨V,rfl⟩ := a.vertex.surjective W
    rw [← Category.assoc,restore_at,Category.assoc,assemble_at,Iso.hom_inv_id_assoc,Category.comp_id]

theorem over : a.iso.hom ≫ Geometry.π hm d = p := by
  apply G.ext
  intro V
  rw [← Category.assoc,show a.iso.hom = a.assemble from rfl,assemble_at,Category.assoc,
    branch_base,G.over]
  rw [← cancel_epi (a.axis V).hom,Iso.hom_inv_id_assoc,axis_over]

theorem label (ho : G.marks none = PLine.infinity) (i : Option (Fin m)) :
    s i ≫ a.iso.hom = FamilyOf.mark (X:=spec K) hm d i := by
  apply (cancel_mono a.iso.inv).mp
  have u := (G.marked i (G.tree.platform hm i) (G.marks i)).mpr ⟨rfl,rfl⟩
  have w := (mark_position hm d (a.vertex (G.tree.platform hm i)) i
    (labelPosition d (RingHom.id K) hm i)).mpr ⟨a.platform i,rfl⟩
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,w,Category.assoc,
    show a.iso.inv = a.restore from rfl,restore_at,← Category.assoc,axis_mark a ho,u]

end Alignment

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
