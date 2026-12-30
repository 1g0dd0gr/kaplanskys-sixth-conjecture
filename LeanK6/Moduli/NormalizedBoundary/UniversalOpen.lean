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

public import LeanK6.Moduli.NormalizedBoundary.UniversalDescent
public import LeanK6.Moduli.NormalizedBoundary.UniversalBranch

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

def overlap (C : Charts X) (i j : C.I) : Set (PrimeSpectrum (C.base i).unop) :=
  {p | ∃ (S : Site) (a : S ⟶ C.base i) (b : S ⟶ C.base j),
    Nonempty ((res X a).obj (C.obj i) ≅ (res X b).obj (C.obj j)) ∧
      ∃ q : PrimeSpectrum S.unop, PrimeSpectrum.comap a.unop.hom.toRingHom q = p}

def OpenOverlaps (C : Charts X) : Prop := ∀ i j, IsOpen (C.overlap i j)

theorem meet_dominant (ho : C.OpenOverlaps) {i j : C.I} (h : C.Meet i j) :
    ∃ (S : Site) (a : S ⟶ C.base i) (b : S ⟶ C.base j), Function.Injective a.unop.hom ∧
      Nonempty ((res X a).obj (C.obj i) ≅ (res X b).obj (C.obj j)) := by
  obtain ⟨T,_,f,g,u⟩ := h
  let q := Classical.arbitrary (PrimeSpectrum T.unop)
  let p := PrimeSpectrum.comap f.unop.hom.toRingHom q
  let η : PrimeSpectrum (C.base i).unop := ⟨⊥,inferInstance⟩
  have sp : η ⤳ p := (PrimeSpectrum.le_iff_specializes _ _).mp (show η.asIdeal ≤ p.asIdeal from bot_le)
  have hm : p ∈ C.overlap i j := ⟨T,f,g,u,q,rfl⟩
  obtain ⟨S,a,b,v,r,e⟩ := sp.mem_open (ho i j) hm
  refine ⟨S,a,b,(RingHom.injective_iff_ker_eq_bot a.unop.hom.toRingHom).mpr ?_,v⟩
  exact le_bot_iff.mp ((Ideal.ker_le_comap (K:=r.asIdeal) _).trans_eq (congrArg PrimeSpectrum.asIdeal e))

theorem assignment_unique (ho : C.OpenOverlaps)
    (h : ∀ i, UniqueGenericBranch (value F (C.obj i))) :
    ∃! _ : C.Assignment F, True := by
  let D (i : C.I) := (h i).choose
  have k (i : C.I) : Vanishes (D i) (value F (C.obj i)) :=
    (generic_iff _ _).mp (h i).choose_spec.1
  have compatible (i j : C.I) (e : C.Meet i j) : D i = D j := by
    obtain ⟨S,a,b,ha,⟨u⟩⟩ := meet_dominant ho e
    have v : (value F (C.obj j)).restrict b ⟶ (value F (C.obj i)).restrict a :=
      inv (change F _ b) ≫ (F.app (.mk (op S))).toFunctor.map u.inv ≫ change F _ a
    have w : Vanishes (D j) (value F (C.obj i)) := Vanishes.reflect a ha
      (Vanishes.change (Vanishes.pull (k j) b) v)
    exact ((h i).choose_spec.2 _ (Vanishes.pull w _)).symm
  exact ⟨⟨D,fun i => (h i).choose_spec.1,compatible⟩,trivial,
    fun a _ => Assignment.ext fun i => (h i).choose_spec.2 _ (a.generic i)⟩

theorem unique_of_generic (gx : Diagram.Groupoids X) (hc : C.Covers) (ho : C.OpenOverlaps)
    (h : ∀ i, UniqueGenericBranch (value F (C.obj i))) : UniqueLift F :=
  (unique_iff gx hc F).mpr (assignment_unique ho h)

theorem unique_of_dominant (gx : Diagram.Groupoids X) (hc : C.Covers) (ho : C.OpenOverlaps)
    (h : ∀ i, ∃ D, Dominates (value F (C.obj i)) D) : UniqueLift F :=
  unique_of_generic gx hc ho fun i => (h i).choose_spec.unique

end Charts
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
