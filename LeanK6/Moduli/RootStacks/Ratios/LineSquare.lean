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

public import LeanK6.Moduli.RootStacks.Ratios.LineErase
public import Mathlib.CategoryTheory.Comma.Basic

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


namespace Line
variable [Fact (2 ≤ m)] [NeZero r]

def identify (X : Section (roots m r) S) :
    (bundle m 1 S).obj (ordinary X) ⟶ (power m r S).obj ((bundle m r S).obj X) where
  app f h g := by
    refine Arrow.mk (fun _ => 1) ?_
    intro k
    rw [Units.val_one,one_mul,tensor_coord,bundle_coord,bundle_coord]
    exact (plain_coord (X.obj f h) k).symm
  natural f h g l := by
    apply hom_ext
    intro k
    rw [scale_comp,scale_comp,scale_push,tensor_change,bundle_change,bundle_change]
    change Units.map _ 1 * _ = _ * 1
    rw [map_one,one_mul,mul_one]
    exact (plain_power (x:=X.obj f h) l (X.change f h l) ((ordinary X).change f h l) k).symm

theorem scalar_identify (X : Section (roots m r) S) (f : T ⟶ S) (h : X.domain f)
    (k : Index m) : scalar (identify X) f h h k = 1 := rfl

theorem left_scalar {X Y : Section (roots m r) S} (p : ordinary X ⟶ ordinary Y)
    (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    scalar ((bundle m 1 S).map p ≫ identify Y) f h g k = localScale (p.app f h g) k :=
  (scalar_comp ((bundle m 1 S).map p) (identify Y) f h g g k).trans
    (mul_one (localScale (p.app f h g) k))

theorem right_scalar {X Y : Section (roots m r) S}
    (p : (bundle m r S).obj X ⟶ (bundle m r S).obj Y)
    (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    scalar (identify X ≫ (power m r S).map p) f h g k = scalar p f h g k ^ r :=
  (scalar_comp (identify X) ((power m r S).map p) f h h g k).trans
    (one_mul (scalar p f h g k ^ r))

omit [NeZero r] in
theorem plain_identical {a b : TreeIndex m} {x : Slice (tree a) r S.unop}
    {y : Slice (tree b) r S.unop} (p : Slice.Arrow x y)
    (q : plainPt x ⟶ plainPt y) (k : Index m) :
    localScale q k = p.scale k ^ r :=
  (linear (x:=read (plainPt x)) (y:=read (plainPt y)) q
    (plainPt_base x) (plainPt_base y) p.base k).trans (p.linear k).symm

omit [NeZero r] in
theorem plain_identical_local {x y : Local m r S} (p : x ⟶ y) (q : plain x ⟶ plain y)
    (k : Index m) : localScale q k = localScale p k ^ r :=
  plain_identical (x:=read x) (y:=read y) p q k

theorem identify_natural {X Y : Section (roots m r) S} (p : X ⟶ Y) :
    ∀ a : ordinary X ⟶ ordinary Y, (bundle m 1 S).map a ≫ identify Y =
      identify X ≫ (power m r S).map ((bundle m r S).map p) := by
  intro a
  apply scalar_ext
  intro T f h g k
  refine (left_scalar a f h g k).trans (Eq.trans ?_ (right_scalar ((bundle m r S).map p) f h g k).symm)
  exact plain_identical_local (x:=X.obj f h) (y:=Y.obj f g) (p.app f h g) (a.app f h g) k

abbrev LineBundleRootData (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :=
  Comma (bundle m 1 S) (power m r S)

def interpret (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Section (roots m r) S ⥤ LineBundleRootData m r S where
  obj X := ⟨ordinary X,(bundle m r S).obj X,identify X⟩
  map p := ⟨(erase m r S).map p,(bundle m r S).map p,identify_natural p _⟩
  map_id X := by
    apply CommaMorphism.ext
    · exact Ordinary.thin _ _
    · exact (bundle m r S).map_id X
  map_comp p q := by
    apply CommaMorphism.ext
    · exact Ordinary.thin _ _
    · exact (bundle m r S).map_comp p q

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
