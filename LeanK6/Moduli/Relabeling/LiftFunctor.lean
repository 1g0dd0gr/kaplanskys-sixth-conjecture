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

public import LeanK6.Moduli.Relabeling.Lift
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchMorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

def atLocal (S : Site) : Local m r S ⥤ Framed m r S :=
  toFrame m r S ⋙ F.app S

theorem atLocal_pull (f : T ⟶ S) (x : Local m r S) :
    ((F.atLocal S).obj x).pull f = (F.atLocal T).obj (x.pull f) :=
  (F.pull f (frame x)).trans (congrArg (F.app T).obj (frame_pull x f))

theorem atLocal_reset (f : T ⟶ S) (x : Local m r S) :
    eqToHom (F.atLocal_pull f x) =
      eqToHom (F.pull f (frame x)) ≫ (F.app T).map (reset x f) := by
  rw [reset,eqToHom_map,eqToHom_trans]

theorem atLocal_natural (f : T ⟶ S) {x y : Local m r S} (p : x ⟶ y) :
    res f ((F.atLocal S).map p) ≫ eqToHom (F.atLocal_pull f y) =
      eqToHom (F.atLocal_pull f x) ≫ (F.atLocal T).map ((roots m r).map f p) := by
  rw [F.atLocal_reset,F.atLocal_reset]
  change res f ((F.app S).map (frameHom x y p)) ≫ _ =
    _ ≫ (F.app T).map (frameHom _ _ _)
  rw [← Category.assoc,F.natural,Category.assoc,Category.assoc,
    ← (F.app T).map_comp,← (F.app T).map_comp,reset_natural]

def rule : Rule (roots m r) (roots m r) m r where
  obj {S} x _ := (F.atLocal S).obj x
  map {S _ _ _ _} p _ := (F.atLocal S).map p
  map_id {S} x _ := (F.atLocal S).map_id x
  map_comp {S _ _ _ _ _ _} p _ q _ := (F.atLocal S).map_comp p q
  pull f x _ := F.atLocal_pull f x
  natural {_ _} f {_ _ _ _} p _ := F.atLocal_natural f p

def lift (S : Site) : Section (roots m r) S ⥤ Section (roots m r) S where
  obj x := F.rule.output x x
  map p := F.rule.outputHom p p
  map_id x := F.rule.output_id x x
  map_comp p q := F.rule.output_comp p p q q

theorem lift_pull (f : T ⟶ S) :
    F.lift S ⋙ Section.pull (roots m r) f = Section.pull (roots m r) f ⋙ F.lift T := rfl

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans

def strong : (roots m r).diagram ⟶ (roots m r).diagram where
  app u := (F.lift u.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality {u v f g} η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [show η = 𝟙 f from Subsingleton.elim _ _,(roots m r).diagram.map₂_id,
      id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.comp_id]
  naturality_id u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ 𝟙 _ = (F.lift u.as.unop).map (𝟙 x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [(F.lift u.as.unop).map_id x,Category.id_comp,Category.id_comp]
  naturality_comp {u v w} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    let z := ((roots m r).diagram.map (f ≫ g)).toFunctor.obj x
    let t := (F.lift v.as.unop).obj (((roots m r).diagram.map f).toFunctor.obj x)
    change 𝟙 _ ≫ 𝟙 _ = (F.lift w.as.unop).map (𝟙 z) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (Section.pull (roots m r) g.as.unop).map (𝟙 t) ≫ 𝟙 _
    rw [(F.lift w.as.unop).map_id z,(Section.pull (roots m r) g.as.unop).map_id t]
    simp only [Category.id_comp]
    exact (Category.id_comp (𝟙 ((Section.pull (roots m r) g.as.unop).obj t))).symm

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

