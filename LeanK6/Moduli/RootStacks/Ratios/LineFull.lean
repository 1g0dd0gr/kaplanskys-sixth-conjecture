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

public import LeanK6.Moduli.RootStacks.Ratios.LineLift
public import LeanK6.Moduli.RootStacks.Ratios.LineSquare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 45000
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
variable [Fact (2 ≤ m)] [NeZero r]
variable {X Y : Section (roots m r) S}

structure Pair (X Y : Section (roots m r) S) where
  left : ordinary X ⟶ ordinary Y
  right : (bundle m r S).obj X ⟶ (bundle m r S).obj Y
  comm : (bundle m 1 S).map left ≫ identify Y = identify X ≫ (power m r S).map right

namespace Pair
variable (p : Pair X Y)

theorem linear (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    localScale (p.left.app f h g) k = scalar p.right f h g k ^ r := by
  have e := congrArg (fun u => scalar u f h g k) p.comm
  exact (left_scalar p.left f h g k).symm.trans (e.trans (right_scalar p.right f h g k))

theorem sections (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    (scalar p.right f h g k : T.unop) * (read (Y.obj f g)).sectionVal k =
      (read (X.obj f h)).sectionVal k := by
  rw [← bundle_coord,← bundle_coord]
  exact scalar_sections p.right f h g k

def lift (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) : X.obj f h ⟶ Y.obj f g :=
  liftArrow (x:=X.obj f h) (y:=Y.obj f g) (p.left.app f h g)
    (scalar p.right f h g) (p.linear f h g) (p.sections f h g)

def recover : X ⟶ Y where
  app f h g := p.lift f h g
  natural f h g l := by
    apply local_ext
    intro k
    exact scalar_change p.right f h g l k

theorem recovered : (bundle m r S).map p.recover = p.right :=
  scalar_ext fun _ _ _ _ => rfl

end Pair

theorem bundle_faithful {p q : X ⟶ Y} (e : (bundle m r S).map p = (bundle m r S).map q) :
    p = q := by
  refine Section.Hom.ext fun f h g => local_ext fun k => ?_
  exact congrArg (fun a => scalar a f h g k) e

theorem faithful {p q : X ⟶ Y} (e : (interpret m r S).map p = (interpret m r S).map q) :
    p = q := bundle_faithful (congrArg CommaMorphism.right e)

theorem full (p : (interpret m r S).obj X ⟶ (interpret m r S).obj Y) :
    ∃ q : X ⟶ Y, (interpret m r S).map q = p := by
  let a := Pair.mk (X:=X) (Y:=Y) p.left p.right p.w
  exact ⟨a.recover,CommaMorphism.ext (Ordinary.thin _ _) a.recovered⟩

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
