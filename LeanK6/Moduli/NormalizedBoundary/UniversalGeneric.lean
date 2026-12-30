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

public import LeanK6.Moduli.NormalizedBoundary.UniversalDense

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

variable {S T U : Site}

def generic (S : Site) : Site := op (CommAlgCat.of ℂ (FractionRing S.unop))

def genericMap (S : Site) : generic S ⟶ S :=
  (CommAlgCat.ofHom (IsScalarTower.toAlgHom ℂ S.unop (FractionRing S.unop))).op

theorem generic_injective (S : Site) [IsDomain S.unop] :
    Function.Injective (genericMap S).unop.hom :=
  IsFractionRing.injective S.unop (FractionRing S.unop)

variable {m r : ℕ} [Fact (2 ≤ m)] {W W' : Ambient m r S} {D : Cut m}

def Vanishes (D : Cut m) (W : Ambient m r S) : Prop :=
  ∀ {T : Site} (f : T ⟶ S) (h : W.domain f),
    (read (W.obj f h)).sectionVal (.inr D) = 0

theorem vanishes_iff (D : Cut m) (W : Ambient m r S) :
    Vanishes D W ↔ OnCut D W :=
  (Equations.oneAt_iff D W).symm.trans (onCut_equations D W).symm

theorem Vanishes.pull (h : Vanishes D W) (f : T ⟶ S) : Vanishes D (W.restrict f) :=
  fun g k => h (g ≫ f) k

theorem Vanishes.reflect (f : T ⟶ S) (hf : Function.Injective f.unop.hom)
    (h : Vanishes D (W.restrict f)) : Vanishes D W := by
  apply (Equations.oneAt_iff _ _).mp
  apply Universal.reflect f hf
  rw [Components.pull_oneAt]
  exact (Equations.oneAt_iff D _).mpr h

theorem Vanishes.change [NeZero r] (h : Vanishes D W) (u : W ⟶ W') : Vanishes D W' :=
  (Equations.oneAt_iff _ _).mp (Equations.stable u ((Equations.oneAt_iff _ _).mpr h))

theorem generic_iff [IsDomain S.unop] (D : Cut m) (W : Ambient m r S) :
    Vanishes D (W.restrict (genericMap S)) ↔ Vanishes D W :=
  ⟨Vanishes.reflect _ (generic_injective S),fun h => h.pull _⟩

abbrev GenericLabels (W : Ambient m r S) :=
  {D : Cut m // Vanishes D (W.restrict (genericMap S))}

def UniqueGenericBranch (W : Ambient m r S) : Prop :=
  ∃! D, Vanishes D (W.restrict (genericMap S))

variable [IsDomain S.unop]

def labels (W : Ambient m r S) : Fiber W ≃ GenericLabels W where
  toFun p := ⟨p.val.existsUnique_oneAt.choose,
    Vanishes.pull ((vanishes_iff _ _).mpr (chart_onCut p p.val.existsUnique_oneAt.choose_spec.1)) _⟩
  invFun d := (chosen d.val W ((vanishes_iff _ _).mp ((generic_iff _ _).mp d.property))).point
  left_inv p := Subtype.ext p.val.existsUnique_oneAt.choose_spec.1.symm
  right_inv d := Subtype.ext (Components.oneAt_unique
    (Components.oneAt S.unop d.val).existsUnique_oneAt.choose_spec.1.symm)

theorem label_spec (p : Fiber W) :
    p.val = Components.oneAt S.unop (labels W p).val :=
  p.val.existsUnique_oneAt.choose_spec.1

def genericFiber [NeZero r] (W : Ambient m r S) : Above W ≌ Discrete (GenericLabels W) :=
  (Above.discrete W).trans (Discrete.equivalence (labels W))

theorem generic_unique_iff (W : Ambient m r S) :
    UniqueGenericBranch W ↔ ∃! _ : Fiber W, True := by
  constructor
  · rintro ⟨D,hD,k⟩
    refine ⟨(labels W).symm ⟨D,hD⟩,trivial,fun p _ => ?_⟩
    apply (labels W).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (k _ (labels W p).property)
  rintro ⟨p,_,k⟩
  refine ⟨(labels W p).val,(labels W p).property,fun D hD => ?_⟩
  rw [← k ((labels W).symm ⟨D,hD⟩) trivial,Equiv.apply_symm_apply]

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
