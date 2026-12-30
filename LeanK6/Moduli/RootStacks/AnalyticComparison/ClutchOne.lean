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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchAlgebraic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open Orbifold.Coproduct
open scoped CategoryTheory.Prod

namespace One

variable {A B C : Orbifold.Atlas}

abbrev joint (S : B.Orb ⥤ A.Orb ⥤ C.Orb) : arg B ⥤ arg A ⥤ arg C :=
  slices (family A) (family B) (family C) (fun _ _ => ()) (fun _ _ => S)

theorem of_eq {X Y : Type*} [Category* X] [Category* Y] {F G : X ⥤ Y} (e : F = G)
    {x y : X} (p : x ⟶ y) : HEq (F.map p) (G.map p) := by subst G; rfl

variable (S : B.Orb ⥤ A.Orb ⥤ C.Orb)

theorem horiz (d : B.Orb) {x y : A.Orb} (p : x ⟶ y) :
    ((joint S).obj ((into B).obj d)).map ((into A).map p) = (into C).map ((S.obj d).map p) :=
  eq_of_heq (of_eq (slices_component (family A) (family B) (family C)
    (fun _ _ => ()) (fun _ _ => S) () d) p)

theorem vert {d e : B.Orb} (q : d ⟶ e) (x : A.Orb) :
    ((joint S).map ((into B).map q)).app ((into A).obj x) = (into C).map ((S.map q).app x) :=
  slices_map (family A) (family B) (family C) (fun _ _ => ()) (fun _ _ => S) () q x

theorem horiz_out (d : arg B) {x y : arg A} (p : x ⟶ y) :
    (out C).map (((joint S).obj d).map p) =
      (S.obj ((out B).obj d)).map ((out A).map p) := by
  have h := horiz S ((out B).obj d) ((out A).map p)
  rw [include_project] at h
  exact (congrArg (out C).map h).trans (project C _)

theorem vert_out {d e : arg B} (q : d ⟶ e) (x : arg A) :
    (out C).map (((joint S).map q).app x) =
      (S.map ((out B).map q)).app ((out A).obj x) := by
  have h := vert S ((out B).map q) ((out A).obj x)
  rw [include_project] at h
  exact (congrArg (out C).map h).trans (project C _)

def distribute :
    CategoryTheory.Functor.uncurry.obj (joint S).flip ⋙ out C ≅
      ((out A).prod (out B)) ⋙ CategoryTheory.Functor.uncurry.obj S.flip :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    rw [Iso.refl_hom,Iso.refl_hom,Category.id_comp,Category.comp_id]
    change (out C).map (((joint S).obj x.2).map f.1 ≫ ((joint S).map f.2).app y.1) =
      (S.obj ((out B).obj x.2)).map ((out A).map f.1) ≫
        (S.map ((out B).map f.2)).app ((out A).obj y.1)
    rw [CategoryTheory.Functor.map_comp,horiz_out,vert_out])

end One

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
