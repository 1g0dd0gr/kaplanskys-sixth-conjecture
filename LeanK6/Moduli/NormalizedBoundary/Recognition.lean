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

public import LeanK6.Moduli.NormalizedBoundary.Fixed
public import LeanK6.Moduli.NormalizedBoundary.Representable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 61000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

variable {W : Ambient m r S}

namespace Presentation

def coordinate (P : Presentation W) (f : T ⟶ S) (X : Above (W.restrict f)) :
    OverChart (P.chart.pull f) :=
  ((P.represented f).functor.obj X).as

theorem coordinate_pull (P : Presentation W) (f : T ⟶ S)
    (X : Above (W.restrict f)) (g : U ⟶ T) :
    P.coordinate (g ≫ f) ((Above.pull (W.restrict f) g).obj X) =
      pullOver (P.coordinate f X) g :=
  P.represented_natural f X g

theorem coordinate_components (P : Presentation W) (f : T ⟶ S) (X : Above (W.restrict f)) :
    (affineLifts (P.chart.pull f) (P.coordinate f X)).components = X.left.components := by
  let g := P.coordinate f X
  have a : P.points f g = Above.point X := (P.points f).apply_symm_apply _
  have b : (affinePoints (P.chart.pull f) g).val = X.left.components := congrArg Subtype.val a
  have k := singleChart_components (P.chart.pull f) (affinePoints _ g)
  rw [affinePoints,Equiv.trans_apply,Equiv.apply_symm_apply] at k
  exact k.trans b

end Presentation

omit [Fact (2 ≤ m)] [NeZero r] in
theorem on_affine (D : Cut m) (x : Local m r S) (g : OverChart x) :
    (affineLifts x g).components = Components.oneAt S.unop D ↔
      RingHom.ker (Slice.branchMap (tree x.index) r D) ≤ RingHom.ker g.val.unop.hom.toRingHom :=
  (affineLifts x g).component_iff D

def Carries (D : Cut m) (x : Local m r S) (g : OverChart x) : Prop :=
  ∀ {T : Site} (f : T ⟶ S), RingHom.ker (Slice.branchMap (tree (x.pull f).index) r D) ≤
    RingHom.ker (pullOver g f).val.unop.hom.toRingHom

omit [Fact (2 ≤ m)] [NeZero r] in
theorem carries_iff (D : Cut m) (x : Local m r S) (g : OverChart x) :
    Carries D x g ↔ (affineLifts x g).components = Components.oneAt S.unop D := by
  rw [on_affine]
  constructor
  · intro h
    exact h (𝟙 S)
  intro h T f a ha
  exact (congrArg f.unop.hom (show g.val.unop.hom a = 0 from h ha)).trans (map_zero _)

def AffineBranch (D : Cut m) (x : Local m r S) : Prop :=
  ∃! g : OverChart x, Carries D x g

omit [Fact (2 ≤ m)] [NeZero r] in
theorem unique_affine (D : Cut m) (x : Local m r S) (g : OverChart x)
    (h : Carries D x g) : AffineBranch D x :=
  ⟨g,h,fun v hv => (affineLifts x).injective
    (Slice.Lifts.ext (((carries_iff D x v).mp hv).trans ((carries_iff D x g).mp h).symm))⟩

omit [Fact (2 ≤ m)] [NeZero r] in
theorem affine_branch_iff (D : Cut m) (x : Local m r S) :
    AffineBranch D x ↔ Slice.OnBranch D (read x) := by
  rw [Slice.branch_lifts]
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨affineLifts x g,(carries_iff D x g).mp h⟩
  rintro ⟨p,h⟩
  apply unique_affine _ _ ((affineLifts x).symm p)
  rw [carries_iff,Equiv.apply_symm_apply,h]

theorem fixed_affine_iff (D : Cut m) (W : Ambient m r S) :
    Fixed D W ↔ ∀ {T : Site} (f : T ⟶ S) (P : Presentation (W.restrict f)),
      AffineBranch D P.chart := by
  constructor
  · rintro ⟨X,e,h⟩ T f P
    let Y : Above W := CostructuredArrow.mk (eqToHom e)
    let Z := (Above.pull W f).obj Y
    have k : Z.left.components = Components.oneAt T.unop D :=
      (congrArg (·.pull f) h).trans (Components.pull_oneAt D f)
    refine unique_affine D (P.chart.pull (𝟙 T)) (P.coordinate (𝟙 T) Z) ?_
    intro U g
    rw [← P.coordinate_pull]
    apply (on_affine D _ _).mp
    exact (P.coordinate_components _ _).trans
      ((congrArg (·.pull g) k).trans (Components.pull_oneAt D g))
  intro h
  apply (fixed_iff D W).mpr
  intro T f hf
  exact (affine_branch_iff D _).mp (h f (presentationAt W f hf))

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
