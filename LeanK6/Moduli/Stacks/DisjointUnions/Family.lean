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

public import LeanK6.Moduli.Stacks.DisjointUnions.Representatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open CategoryTheory
open CategoryTheory.Sigma

variable {ι : Type} (A : ι → Atlas)
    {Y : Type} [Category.{0} Y] {B : Type} [Category.{0} B]

def combine (F : ∀ i, (A i).Orb ⥤ Y) : (atlas A).Orb ⥤ Y :=
  split A ⋙ CategoryTheory.Sigma.desc (C := fun i => (A i).Orb) F

theorem embed_combine (F : ∀ i, (A i).Orb ⥤ Y) (i : ι) :
    embed A i ⋙ combine A F = F i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y p => ?_
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact congrArg (CategoryTheory.Sigma.desc F).map (split_embed A p)

def parametric (F : ∀ i, B ⥤ (A i).Orb ⥤ Y) : B ⥤ (atlas A).Orb ⥤ Y where
  obj b := combine A fun i => (F i).obj b
  map {b c} p := CategoryTheory.Functor.whiskerLeft (split A)
    (CategoryTheory.Sigma.natTrans
      (F := CategoryTheory.Sigma.desc (fun i => (F i).obj b))
      (G := CategoryTheory.Sigma.desc (fun i => (F i).obj c)) (fun i => (F i).map p))
  map_id b := by
    ext x
    obtain ⟨i,x,rfl⟩ := all_objects A x
    exact congrArg (fun α : (F i).obj b ⟶ (F i).obj b => α.app x) ((F i).map_id b)
  map_comp {b c d} p q := by
    ext x
    obtain ⟨i,x,rfl⟩ := all_objects A x
    exact congrArg (fun α : (F i).obj b ⟶ (F i).obj d => α.app x) ((F i).map_comp p q)

theorem admissible {Z : Atlas} (a : ∀ i, Representatives (A i).Orb)
    (b : Representatives Z.Orb) (F : (atlas A).Orb ⥤ Z.Orb)
    (h : ∀ i, (a i).Admissible b (embed A i ⋙ F)) :
    (representatives A a).Admissible b F where
  semisimple E s := (semisimple_iff A _).mpr fun i => (h i).semisimple E s
  pull E s c := by
    obtain ⟨u,rfl⟩ := E.class_surjective c
    apply cocycle_ext A (E.pull F)
    intro i
    have t : (E.pull F).Semisimple := (semisimple_iff A _).mpr fun j => (h j).semisimple E s
    exact (restrict_lift A a (E.pull F) t _ i).trans ((h i).pull E s (E.classOf u))

variable {δ ζ : Type} (D : δ → Atlas) (Z : ζ → Atlas) (k : ι → δ → ζ)
  (S : ∀ i j, (D j).Orb ⥤ (A i).Orb ⥤ (Z (k i j)).Orb)

def slices : (atlas D).Orb ⥤ (atlas A).Orb ⥤ (atlas Z).Orb :=
  combine D fun j => parametric A fun i =>
    S i j ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (k i j))

theorem slices_component (i : ι) {j : δ} (d : (D j).Orb) :
    embed A i ⋙ (slices A D Z k S).obj ((embed D j).obj d) =
      (S i j).obj d ⋙ embed Z (k i j) :=
  embed_combine A (fun a => (S a j).obj d ⋙ embed Z (k a j)) i

theorem slices_map (i : ι) {j : δ} {d d' : (D j).Orb} (γ : d ⟶ d') (x : (A i).Orb) :
    ((slices A D Z k S).map ((embed D j).map γ)).app ((embed A i).obj x) =
      (embed Z (k i j)).map (((S i j).map γ).app x) := by
  let F := fun b => parametric A fun a =>
    S a b ⋙ (CategoryTheory.Functor.whiskeringRight _ _ _).obj (embed Z (k a b))
  exact congrArg (fun f : (summand D j).obj d ⟶ (summand D j).obj d' =>
    ((CategoryTheory.Sigma.desc F).map f).app ((embed A i).obj x)) (split_embed D γ)

theorem slices_admissible (a : ∀ i, Representatives (A i).Orb)
    (b : ∀ l, Representatives (Z l).Orb)
    (h : ∀ i j d, (a i).Admissible (b (k i j)) ((S i j).obj d)) (d : (atlas D).Orb) :
    (representatives A a).Admissible (representatives Z b) ((slices A D Z k S).obj d) := by
  apply admissible
  intro i
  obtain ⟨j,u,rfl⟩ := all_objects D d
  rw [slices_component]
  exact (h i j u).comp (embed_admissible Z b (k i j))

end LeanK6.Divisibility.Orbifold.Coproduct
end
