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

public import LeanK6.Moduli.RootStacks.Ratios.Canonical
public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Equation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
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

variable {L M : Bundle m S} (k : Index m)

def Vanishing (L : Bundle m S) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : L.domain f), coord (L.obj f h) k = 0

theorem vanishing_local (P : Sieve S) (hp : P ∈ etaleTopology S)
    (e : ∀ {T : Site} (f : T ⟶ S) (h : L.domain f), P f → coord (L.obj f h) k = 0) :
    Vanishing k L := by
  intro T f h
  refine Frame.Transport.unique_scalar (etaleTopology.pullback_stable f hp) _ _ (fun g hg => ?_)
  rw [map_zero,← coord_pull,← sections (L.change f h g) k,e _ _ hg,mul_zero]

theorem vanishing_map (p : L ⟶ M) (h : Vanishing k L) : Vanishing k M := by
  refine vanishing_local k L.domain L.cover ?_
  intro T f g u
  apply (scalar p f u g k).isUnit.mul_right_inj.mp
  rw [scalar_sections,h f u,mul_zero]

theorem vanishing_iff (p : L ⟶ M) : Vanishing k L ↔ Vanishing k M :=
  ⟨vanishing_map k p,vanishing_map k (Groupoid.inv p)⟩

theorem vanishing_pull (p : T ⟶ S) (h : Vanishing k L) :
    Vanishing k (L.restrict p) :=
  fun f g => h (f ≫ p) g

variable [Fact (2 ≤ m)] [NeZero r]

abbrev zeroLocus (D : Cut m) (Z : Roots m r S) := Vanishing (.inr D) Z.right

theorem zeroLocus_map (D : Cut m) {Z Z' : Roots m r S} (u : Z ⟶ Z') :
    zeroLocus D Z ↔ zeroLocus D Z' :=
  vanishing_iff _ u.right

theorem base_equation (D : Cut m) (Z : Roots m r S) :
    Vanishing (.inr D) ((canonical m S).obj Z.left) ↔
    ∀ {T : Site} (f : T ⟶ S) (h : Z.right.domain f),
      coord (Z.right.obj f h) (.inr D) ^ r = 0 := by
  rw [vanishing_iff _ Z.hom]
  constructor <;> intro g T f h <;> simpa only [tensor_coord] using g f h

theorem zeroLocus_base (D : Cut m) (Z : Roots m r S) (e : zeroLocus D Z) :
    Vanishing (.inr D) ((canonical m S).obj Z.left) := by
  apply (base_equation D Z).mpr
  intro T f h
  rw [e f h,zero_pow (NeZero.ne r)]

theorem zeroLocus_iff (D : Cut m) (X : Section (roots m r) S) :
    zeroLocus D ((classify m r S).functor.obj X) ↔
    ∀ {T : Site} (f : T ⟶ S) (h : X.domain f),
      Slice.Contains (Slice.ordinary (tree (X.obj f h).index) r D).radical (read (X.obj f h)) := by
  unfold zeroLocus
  rw [classify_right]
  constructor
  · intro p T f h
    exact (Slice.reduced_iff D _).mpr ((bundle_coord X f h (.inr D)).symm.trans (p f h))
  · intro p T f h
    exact (bundle_coord X f h (.inr D)).trans ((Slice.reduced_iff D _).mp (p f h))

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
