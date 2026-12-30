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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchMorphisms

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

open Framed
namespace Rule
variable {A B : Atlas} [A.Prestack] [B.Prestack] (F : Rule A B m r)
  {X X' X'' : Section A S} {Y Y' Y'' : Section B S}

theorem output_id (X : Section A S) (Y : Section B S) :
    F.outputHom (𝟙 X) (𝟙 Y) = 𝟙 (F.output X Y) := by
  refine Section.Hom.ext (fun f h _ => ?_)
  exact (congrArg ((F.selected X Y f h).map (F.selected X Y f h))
    (F.map_id _ _)).trans (Normal.map_id _)

omit [NeZero r] in
theorem raw_comp (p : X ⟶ X') (q : Y ⟶ Y') (a : X' ⟶ X'') (b : Y' ⟶ Y'') (f : T ⟶ S)
    (x : X.domain f) (y : Y.domain f) (u : X'.domain f) (v : Y'.domain f)
    (i : X''.domain f) (j : Y''.domain f) :
    F.raw (p ≫ a) (q ≫ b) f x y i j =
      F.raw p q f x y u v ≫ F.raw a b f u v i j := by
  rw [raw,raw,raw,Section.app_comp p a f x u i,Section.app_comp q b f y v j,F.map_comp]

theorem output_comp (p : X ⟶ X') (q : Y ⟶ Y') (a : X' ⟶ X'') (b : Y' ⟶ Y'') :
    (show F.output X Y ⟶ F.output X'' Y'' from F.outputHom (p ≫ a) (q ≫ b)) =
      (show F.output X Y ⟶ F.output X' Y' from F.outputHom p q) ≫ F.outputHom a b := by
  refine Section.Hom.ext_cover (F.output X' Y').cover (fun f h k u => ?_)
  rw [Section.app_comp _ _ f h u k]
  refine Eq.trans (congrArg ((F.selected X Y f h).map (F.selected X'' Y'' f k))
    (F.raw_comp p q a b f (F.left X Y f h) (F.right X Y f h)
      (F.left X' Y' f u) (F.right X' Y' f u) (F.left X'' Y'' f k) (F.right X'' Y'' f k))) ?_
  exact (Normal.map_comp _ (F.selected X' Y' f u) _ _ _).symm

open scoped CategoryTheory.Prod

def apply (S : Site) : Section A S × Section B S ⥤ Section (roots m r) S where
  obj x := F.output x.1 x.2
  map p := F.outputHom p.1 p.2
  map_id x := F.output_id x.1 x.2
  map_comp p q := F.output_comp p.1 p.2 q.1 q.2

theorem apply_pull (f : T ⟶ S) :
    F.apply S ⋙ Section.pull (roots m r) f =
      ((Section.pull A f).prod (Section.pull B f)) ⋙ F.apply T := rfl

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
