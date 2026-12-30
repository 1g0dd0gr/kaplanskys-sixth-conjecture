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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleHomeomorphism
public import LeanK6.Moduli.Stacks.Orbifolds.Comparison

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra SiteCover Topology

namespace Bundled
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

def objectMap (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Realization m r).Obj ≃ₜ (presentation m r).Obj :=
  (objects m r).trans (presentation m r).point.symm

def homMap (x y : (Realization m r).Obj) :
    (x ⟶ y) ≃ (objectMap m r x ⟶ objectMap m r y) :=
  ((arrowRead (familyPoint x) (familyPoint y)).symm).trans
    ((diagonal m r).equiv (x:=x.val) (y:=y.val))

theorem over_id (x : (Realization m r).Obj) : over (𝟙 x) = 𝟙 (familyPoint x) :=
  (arrowRead (familyPoint x) (familyPoint x)).symm_apply_eq.mpr (arrowRead_id _).symm

theorem over_comp {x y z : (Realization m r).Obj} (p : x ⟶ y) (q : y ⟶ z) :
    over (p ≫ q) = over p ≫ over q := by
  apply (arrowRead (familyPoint x) (familyPoint z)).symm_apply_eq.mpr
  rw [arrowRead_comp,over,over,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

def toPresentation (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Realization m r).Obj ⥤ (presentation m r).Obj where
  obj := objectMap m r
  map := homMap _ _
  map_id x := Subtype.ext ((congrArg (diagonal m r).encode (over_id x)).trans
    ((diagonal m r).e_app x.val).symm)
  map_comp p q := Subtype.ext ((congrArg (diagonal m r).encode (over_comp p q)).trans
    ((diagonal m r).mul_encode (over p) (over q)
      (((diagonal m r).stop (over p)).trans ((diagonal m r).start (over q)).symm)).symm)

def fullPresentation : (toPresentation m r).FullyFaithful where
  preimage {x y} p := (homMap x y).symm p
  map_preimage {x y} p := (homMap x y).apply_symm_apply p
  preimage_map {x y} p := (homMap x y).symm_apply_apply p

def modelMap (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Orbifold.Atlas.Map (Realization m r) (presentation m r).atlas where
  base := toPresentation m r
  objects := (objectMap m r).continuous
  arrows := ((presentation m r).continuous_arrows _).mpr (arrows m r).continuous

theorem covering_of_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (e : X ≃ₜ Y) : IsCoveringMap e := by
  let : T2Space X := e.symm.t2Space
  intro y
  refine e.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph ?_ ?_
  · exact (Set.finite_singleton y).preimage e.injective.injOn
  exact fun _ _ => ⟨e.toOpenPartialHomeomorph,Set.mem_univ _,rfl⟩

def refinement (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Orbifold.Atlas.Refinement (Realization m r) (presentation m r).atlas where
  proj := modelMap m r
  onto := (objectMap m r).surjective
  covering := covering_of_homeo (objectMap m r)
  full := (fullPresentation (m:=m) (r:=r)).full
  faithful := (fullPresentation (m:=m) (r:=r)).faithful
  continuous_family _ _ _ h := code_inducing.continuous_iff.mpr
    ((presentation m r).continuous_code.comp h)

def orbifoldEquivalence (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Realization m r).Orb ≌ (presentation m r).atlas.Orb :=
  (refinement m r).equivalence

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
