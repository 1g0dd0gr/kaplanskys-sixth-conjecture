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

public import LeanK6.Moduli.UniversalCurve.Components.TreeAlignment
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projectivities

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

variable (V : G.tree.Vertex)

def matrix : Contraction.Change K :=
  ⟨a.b V - a.a V,a.a V,0,1,by
    simpa only [mul_one,mul_zero,sub_zero] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (a.ne V).symm))⟩

def axis : line (spec K) ≅ line (spec K) :=
  automorphism (spec K) (a.matrix V)

theorem axis_over : (a.axis V).hom ≫ proj (spec K) = proj (spec K) :=
  projectivity_base _ _

theorem axis_root :
    Geometry.constant PLine.infinity ≫ (a.axis V).hom = Geometry.constant PLine.infinity := by
  rw [axis,at_constant,(FractionalLinear.fixed _).mpr (show (a.matrix V).c = 0 from rfl)]

theorem axis_affine (z : K) :
    Geometry.constant (PLine.affine z) ≫ (a.axis V).hom =
      Geometry.constant (PLine.affine (a.a V + (a.b V - a.a V) * z)) := by
  rw [axis,at_constant]
  apply congrArg Geometry.constant
  apply (FractionalLinear.affine _).mpr
  simp only [matrix,zero_mul,zero_add,mul_one,add_comm]

theorem axis_attach (N : G.tree.Node) :
    Geometry.constant (PLine.affine (attaching d (a.edge N))) ≫
      (a.axis (G.tree.parent N)).hom = Geometry.constant (PLine.affine (G.attachment N)) := by
  rw [axis_affine,a.attachment]

theorem axis_mark (ho : G.marks none = PLine.infinity) (i : Option (Fin m)) :
    Geometry.constant (labelPosition d (RingHom.id K) hm i) ≫
      (a.axis (G.tree.platform hm i)).hom = Geometry.constant (G.marks i) := by
  cases i with
  | none => rw [ho,labelPosition,a.axis_root]
  | some i =>
    rw [labelPosition,RingHom.id_apply,axis_affine,a.marks]
    rw [a.platform]
    rfl

end Alignment

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
