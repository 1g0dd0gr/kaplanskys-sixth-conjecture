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

public import LeanK6.Moduli.RootStacks.Ratios.LineFunctor
public import LeanK6.Moduli.RootStacks.Ratios.Equivalence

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

def tensor (m r : ℕ) [NeZero r] : Rule (atlas m) m where
  coord x k := coord x k ^ r
  mark x i := zero_pow (NeZero.ne r)
  pull x f k := by rw [coord_pull,map_pow]
  weight p k := scale p k ^ r
  sections p k := by rw [Units.val_pow_eq_pow_val,← mul_pow,sections]
  id x k := one_pow _
  comp p q k := mul_pow _ _ _
  push {_ _} f {_ _} p k := (map_pow _ _ _).symm

abbrev power (m r : ℕ) [NeZero r] (S : Site) : Bundle m S ⥤ Bundle m S :=
  (tensor m r).functor S

variable [NeZero r]

theorem tensor_coord (r : ℕ) [NeZero r] (L : Bundle m S)
    (f : T ⟶ S) (h : L.domain f) (k : Index m) :
    coord (((power m r S).obj L).obj f h) k = coord (L.obj f h) k ^ r :=
  (tensor m r).section_coord L f h k

theorem tensor_change (r : ℕ) [NeZero r] (L : Bundle m S)
    (f : T ⟶ S) (h : L.domain f) (g : U ⟶ T) (k : Index m) :
    scale (((power m r S).obj L).change f h g) k = scale (L.change f h g) k ^ r := rfl

theorem tensor_scalar (r : ℕ) [NeZero r] {L M : Bundle m S} (p : L ⟶ M)
    (f : T ⟶ S) (h : L.domain f) (g : M.domain f) (k : Index m) :
    scalar ((power m r S).map p) f h g k = scalar p f h g k ^ r := rfl

variable [Fact (2 ≤ m)]

def localScale {x y : Local m r S} (p : x ⟶ y) (k : Index m) : S.unopˣ :=
  (show Slice.Arrow (read x) (read y) from p).scale k

def system (m r : ℕ) [Fact (2 ≤ m)] : Rule (roots m r) m where
  coord x k := (read x).sectionVal k
  mark _ _ := rfl
  pull x f k := by rw [read_pull,Slice.section_push]; rfl
  weight p k := localScale p k
  sections p k := p.sections k
  id _ _ := rfl
  comp _ _ _ := rfl
  push {_ _} _ {_ _} _ _ := rfl

abbrev bundle (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Section (roots m r) S ⥤ Bundle m S :=
  (system m r).functor S

theorem bundle_coord (X : Section (roots m r) S) (f : T ⟶ S)
    (h : X.domain f) (k : Index m) :
    coord (((bundle m r S).obj X).obj f h) k = (read (X.obj f h)).sectionVal k :=
  (system m r).section_coord X f h k

theorem bundle_change (X : Section (roots m r) S)
    (f : T ⟶ S) (h : X.domain f) (g : U ⟶ T) (k : Index m) :
    scale (((bundle m r S).obj X).change f h g) k = localScale (X.change f h g) k := rfl

theorem bundle_scalar {X Y : Section (roots m r) S} (p : X ⟶ Y)
    (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    scalar ((bundle m r S).map p) f h g k = localScale (p.app f h g) k := rfl

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
