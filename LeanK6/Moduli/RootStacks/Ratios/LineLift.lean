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
variable [Fact (2 ≤ m)]

def liftPt {a b : TreeIndex m} {x : Slice (tree a) r S.unop} {y : Slice (tree b) r S.unop}
    (q : plainPt x ⟶ plainPt y) (s : Index m → S.unopˣ)
    (h : ∀ k, localScale q k = s k ^ r)
    (e : ∀ k, (s k : S.unop) * y.sectionVal k = x.sectionVal k) : Slice.Arrow x y := by
  have v := (show Slice.Arrow (read (plainPt x)) (read (plainPt y)) from q).base
  have b : x.base.Common y.base := by
    rw [plainPt_base,plainPt_base] at v
    exact v
  refine ⟨b,s,fun k => ?_,e⟩
  rw [← h]
  exact linear (x:=read (plainPt x)) (y:=read (plainPt y)) q
    (plainPt_base x) (plainPt_base y) b k

def liftArrow {x y : Local m r S} (q : plain x ⟶ plain y) (s : Index m → S.unopˣ)
    (h : ∀ k, localScale q k = s k ^ r)
    (e : ∀ k, (s k : S.unop) * (read y).sectionVal k = (read x).sectionVal k) : x ⟶ y :=
  liftPt (x:=read x) (y:=read y) q s h e

theorem local_ext {x y : Local m r S} {p q : x ⟶ y}
    (e : ∀ k, localScale p k = localScale q k) : p = q :=
  Slice.Arrow.ext e

theorem local_comp {x y z : Local m r S} (p : x ⟶ y) (q : y ⟶ z) (k : Index m) :
    localScale (p ≫ q) k = localScale p k * localScale q k := rfl

theorem local_push {x y : Local m r S} (f : T ⟶ S) (p : x ⟶ y) (k : Index m) :
    localScale ((roots m r).map f p) k = Units.map f.unop.hom.toMonoidHom (localScale p k) := rfl

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
