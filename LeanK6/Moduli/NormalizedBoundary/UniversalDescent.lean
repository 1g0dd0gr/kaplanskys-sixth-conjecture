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

public import LeanK6.Moduli.NormalizedBoundary.UniversalAssignment
public import LeanK6.Moduli.NormalizedBoundary.UniversalProperty

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

namespace Charts

variable {F : X ⟶ (roots m r).diagram} {C : Charts X}

theorem record_injective (h : C.Covers) :
    Function.Injective (C.record (F:=F)) := by
  intro p q e
  apply System.ext
  intro S x
  apply Components.unique (h x)
  rintro T f ⟨i,hi⟩
  rw [record_label p hi,record_label q hi,e]

variable (gx : Diagram.Groupoids X) (h : C.Covers)

def Assignment.extend (a : C.Assignment F) : System F where
  point x := (a.glue h x).choose
  agree := by
    intro S x y u
    let := gx (.mk (op S))
    apply Components.unique (h x)
    rintro T f ⟨i,k⟩
    exact ((a.glue h x).choose_spec.1 f i k).trans
      ((a.glue h y).choose_spec.1 f i (k.transport (asIso u))).symm
  base := by
    intro S T x f
    apply Components.unique (h ((res X f).obj x))
    rintro U g ⟨i,k⟩
    exact ((a.glue h _).choose_spec.1 g i k).trans
      ((a.glue h x).choose_spec.1 (g ≫ f) i k.comp).symm

include gx h in
theorem record_extend (a : C.Assignment F) :
    C.record (a.extend gx h) = a := by
  apply Assignment.ext
  intro i
  have k := record_label (a.extend gx h) (C.hit_self i)
  have e := (a.glue h _).choose_spec.1 _ _ (C.hit_self i)
  exact Components.oneAt_unique (k.symm.trans e)

def systems (F : X ⟶ (roots m r).diagram) : System F ≃ C.Assignment F where
  toFun := C.record
  invFun := Assignment.extend gx h
  left_inv p := record_injective h (record_extend gx h (C.record p))
  right_inv := record_extend gx h

def classification (F : X ⟶ (roots m r).diagram) :
    Mappings F ≌ Discrete (C.Assignment F) :=
  (Mappings.discrete F).trans (Discrete.equivalence (systems gx h F))

include gx h in
theorem factor_iff (F : X ⟶ (roots m r).diagram) :
    (∃ L : X ⟶ diagram m r, Nonempty (L ≫ forget m r ≅ F)) ↔ Nonempty (C.Assignment F) :=
  (lift_iff F).trans (systems gx h F).nonempty_congr

include gx h in
theorem unique_iff (F : X ⟶ (roots m r).diagram) :
    UniqueLift F ↔ ∃! _ : C.Assignment F, True := by
  rw [uniqueLift_iff]
  let E := systems gx h F
  constructor
  · rintro ⟨p,_,hp⟩
    exact ⟨E p,trivial,fun q _ => E.symm.injective ((hp _ trivial).trans (E.symm_apply_apply p).symm)⟩
  rintro ⟨q,_,hq⟩
  exact ⟨E.symm q,trivial,fun p _ => E.injective ((hq _ trivial).trans (E.apply_symm_apply q).symm)⟩

end Charts
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
