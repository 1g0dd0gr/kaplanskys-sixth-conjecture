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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Orbifold Orbifold.Coproduct

namespace Switch

variable {ι δ ζ : Type} (A : ι → Atlas) (D : δ → Atlas) (Z : ζ → Atlas)
    (k : ι → δ → ζ) (S : ∀ i j, (D j).Orb ⥤ (A i).Orb ⥤ (Z (k i j)).Orb)

theorem slices_horizontal {i : ι} {x y : (A i).Orb} (q : x ⟶ y) (j : δ) (d : (D j).Orb) :
    ((slices A D Z k S).obj ((embed D j).obj d)).map ((embed A i).map q) =
      (embed Z (k i j)).map (((S i j).obj d).map q) := by
  let F := fun a => (S a j).obj d ⋙ embed Z (k a j)
  exact congrArg (CategoryTheory.Sigma.desc F).map (split_embed A q)

variable (l : δ → ι → ζ) (T : ∀ j i, (A i).Orb ⥤ (D j).Orb ⥤ (Z (l j i)).Orb)

def assemble (η : ∀ i j,
    S i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (k i j)) ⟶
      (T j i ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (l j i))).flip) :
    slices A D Z k S ⟶ (slices D A Z l T).flip where
  app d := {
    app x := ((η ((split A).obj x).1 ((split D).obj d).1).app ((split D).obj d).2).app ((split A).obj x).2
    naturality {x y} f := by
      obtain ⟨j,d,rfl⟩ := all_objects D d
      obtain ⟨i,x,rfl⟩ := all_objects A x
      obtain ⟨i',y,rfl⟩ := all_objects A y
      obtain rfl := same_index A f
      obtain ⟨q,rfl⟩ := (embed A i).map_surjective f
      change ((slices A D Z k S).obj ((embed D j).obj d)).map ((embed A i).map q) ≫ _ =
        _ ≫ ((slices D A Z l T).map ((embed A i).map q)).app ((embed D j).obj d)
      rw [slices_horizontal,slices_map]
      exact ((η i j).app d).naturality q }
  naturality {d e} g := by
    apply NatTrans.ext
    funext x
    obtain ⟨j,d,rfl⟩ := all_objects D d
    obtain ⟨j',e,rfl⟩ := all_objects D e
    obtain rfl := same_index D g
    obtain ⟨q,rfl⟩ := (embed D j).map_surjective g
    obtain ⟨i,x,rfl⟩ := all_objects A x
    change ((slices A D Z k S).map ((embed D j).map q)).app ((embed A i).obj x) ≫ _ =
      _ ≫ ((slices D A Z l T).obj ((embed A i).obj x)).map ((embed D j).map q)
    rw [slices_map,slices_horizontal]
    exact NatTrans.congr_app ((η i j).naturality q) x

end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
