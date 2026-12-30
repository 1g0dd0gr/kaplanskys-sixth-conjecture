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

public import LeanK6.Moduli.RootStacks.Ratios.LineRule

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable {A : Atlas} [A.Prestack] {X Y Z : Section A S}

namespace Rule
variable (F : Rule A m)

theorem map_id (X : Section A S) : F.map (𝟙 X) = 𝟙 (F.obj X) := by
  refine Section.Hom.ext fun f hx hy => hom_ext fun k => ?_
  rw [map_scale,Section.app_id,Section.app_id,F.id,scale_id]

theorem map_comp (p : X ⟶ Y) (q : Y ⟶ Z) : F.map (p ≫ q) = F.map p ≫ F.map q := by
  refine Section.Hom.ext_cover Y.cover fun f hx hz hy => hom_ext fun k => ?_
  rw [map_scale,Section.app_comp p q f _ hy,Section.app_comp (F.map p) (F.map q) f _ hy,
    scale_comp,F.comp,map_scale,map_scale]

def functor (S : Site) : Section A S ⥤ Bundle m S where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

theorem pull_functor (f : T ⟶ S) :
    Section.pull A f ⋙ F.functor T = F.functor S ⋙ Section.pull (atlas m) f := rfl

end Rule

variable {L M N : Bundle m S}

def scalar (p : L ⟶ M) (f : T ⟶ S) (h : L.domain f) (g : M.domain f) (k : Index m) :
    T.unopˣ := scale (p.app f h g) k

theorem scalar_comp (p : L ⟶ M) (q : M ⟶ N) (f : T ⟶ S) (h : L.domain f)
    (g : M.domain f) (u : N.domain f) (k : Index m) :
    scalar (p ≫ q) f h u k = scalar p f h g k * scalar q f g u k := by
  rw [scalar,Section.app_comp p q f h g u]
  rfl

theorem scalar_sections (p : L ⟶ M) (f : T ⟶ S) (h : L.domain f) (g : M.domain f)
    (k : Index m) : (scalar p f h g k : T.unop) * coord (M.obj f g) k = coord (L.obj f h) k :=
  sections (p.app f h g) k

theorem scalar_change (p : L ⟶ M) (f : T ⟶ S) (h : L.domain f) (g : M.domain f)
    (l : U ⟶ T) (k : Index m) :
    Units.map l.unop.hom.toMonoidHom (scalar p f h g k) * scale (M.change f g l) k =
      scale (L.change f h l) k * scalar p (l ≫ f) (L.domain.downward_closed h l)
        (M.domain.downward_closed g l) k :=
  congrArg (fun a => scale a k) (p.natural f h g l)

theorem scalar_ext {p q : L ⟶ M} (e : ∀ {T : Site} (f : T ⟶ S)
    (h : L.domain f) (g : M.domain f) (k : Index m), scalar p f h g k = scalar q f h g k) :
    p = q := Section.Hom.ext fun f h g => hom_ext (e f h g)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
