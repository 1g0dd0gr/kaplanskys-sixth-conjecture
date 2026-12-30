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

public import LeanK6.Moduli.RootStacks.Ratios.FrameDescent
public import LeanK6.Moduli.RootStacks.Ratios.LineFull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000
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


namespace Line.LineBundleRootData
open Clutching
variable [Fact (2 ≤ m)] [NeZero r] (Z : LineBundleRootData m r S)

theorem base (f : T ⟶ S) (h : normalized Z f) :
    (read ((recover Z).obj f h)).base.Common (read (Z.left.obj f h.choose.1)).base :=
  (iso Z f h).base

def toBase : ordinary (recover Z) ⟶ Z.left := by
  apply Ordinary.descend
  intro T f h g
  change (entries (plain ((recover Z).obj f h))).Rel (entries (Z.left.obj f g))
  rw [plain_entries]
  exact Data.common_iff.mp (base Z f h)

omit [NeZero r] in
theorem baseWeight {a : TreeIndex m} (x : Slice (tree a) r T.unop)
    (y : Local m 1 T) (p : plainPt x ⟶ y) (b : x.base.Common (read y).base) (k : Index m) :
    localScale p k = b.weight Fact.out k :=
  linear (x:=read (plainPt x)) (y:=read y) p (plainPt_base x) rfl b k

theorem toBase_scale (f : T ⟶ S) (h : normalized Z f) (k : Index m) :
    localScale ((toBase Z).app f h h.choose.1) k = (base Z f h).weight Fact.out k :=
  baseWeight (read ((recover Z).obj f h)) _ _ (base Z f h) k

theorem square (f : T ⟶ S) (h : normalized Z f) (g : U ⟶ T) :
    Framed.res g (iso Z f h) ≫ change Z f h.choose g =
      reset ((recover Z).obj f h) g ≫ frameHom _ _ ((recover Z).change f h g) ≫
        iso Z (g ≫ f) ((normalized Z).downward_closed h g) := by
  rw [transition]
  simp only [Category.assoc,IsIso.hom_inv_id_assoc,IsIso.inv_hom_id,Category.comp_id]

theorem factor (f : T ⟶ S) (h : normalized Z f) (g : U ⟶ T) (k : Index m) :
    Units.map g.unop.hom.toMonoidHom (Framed.scale (iso Z f h) k) *
        scale (Z.right.change f h.choose.2 g) k =
      localScale ((recover Z).change f h g) k *
        Framed.scale (iso Z (g ≫ f) ((normalized Z).downward_closed h g)) k := by
  have e := congrArg (fun u => Framed.scale u k) (square Z f h g)
  simp only [Framed.scale_comp,Framed.scale_push,reset,Framed.scale_eqToHom,one_mul] at e
  exact e

def toLine : (bundle m r S).obj (recover Z) ⟶ Z.right where
  app f h g := by
    refine Arrow.mk (Framed.scale (iso Z f h)) ?_
    intro k
    rw [bundle_coord]
    exact (iso Z f h).sections k
  natural f h _ g := by
    apply hom_ext
    exact factor Z f h g

theorem toLine_scalar (f : T ⟶ S) (h : normalized Z f) (k : Index m) :
    scalar (toLine Z) f h h.choose.2 k = Framed.scale (iso Z f h) k := rfl

end Line.LineBundleRootData

end LeanK6.Divisibility.RootAlgebra.Ratios
end
