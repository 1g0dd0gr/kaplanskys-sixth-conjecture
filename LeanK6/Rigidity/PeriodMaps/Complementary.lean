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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyForm
public import LeanK6.Rigidity.PeriodMaps.Canonical
public import LeanK6.Rigidity.PeriodMaps.Four

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6100
set_option maxHeartbeats 1250000

/-! §§4.1–4.2. A simultaneous family on the invariant spaces of raw
words. The braid prism identifies the two period classes. The direct
sum argument then transports the primitives at each point. This gives
precisely the descent relations on every tensor of disk quotients. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module Atlas Cochain InvariantIntegral
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.TraceBounds.AntipodeTrace
open scoped unitInterval
universe u v
variable {k : Type u} [Field k] {J : Type v} [Ring J] [HopfAlgebra k J]
  {P₀ : Pieces k} (A : Action J P₀)
local notation "W" => fun i => invSpace (Action.src A i)

def dualMove {i j} (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j) :
    Dual k (W j) →ₗ[k] Dual k (W i) :=
  LinearMap.dualMap (onInv (A.src i) (A.src j) f.toLinearMap (A.moves f hf))

def alongMove (X : Type) {i j} (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j) :
    (X → Dual k (W j)) →ₗ[k] X → Dual k (W i) where
  toFun z t := dualMove A f hf (z t)
  map_add' z w := funext fun t => map_add _ (z t) (w t)
  map_smul' c z := funext fun t => map_smul _ c (z t)

structure Primitives (G X : Type) [Group G] where
  p : ∀ i, Period k G (Dual k (W i))
  L : ∀ i, H1 (p i).T →ₗ[k] X → Dual k (W i)
  equiv : ∀ ⦃i j⦄ (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j) g z,
    dualMove A f hf ((p j).T g z) = (p i).T g (dualMove A f hf z)
  prism : ∀ ⦃i j⦄ (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j),
    ∃ t, ∀ g, (p i).b g = dualMove A f hf ((p j).b g) + (t - (p i).T g t)
  shear : ∀ ⦃i j⦄ (f : P₀.leaf i ≃ₗ[k] P₀.leaf j) (hf : f ∈ P₀.moves i j) x y,
    (L j x, L i (y + Canonical.mapH (p j).T (p i).T (dualMove A f hf) (equiv f hf) x)) =
    (L j x, L i y + alongMove A X f hf (L j x))

abbrev Complementary (r : ℕ) := Primitives A (Four.Framed r) unitInterval

variable {A} {G X : Type} [Group G]

def Primitives.values (d : Primitives A G X) (t : X) :
    ∀ i, Dual k (W i) := fun i => d.L i (cls (d.p i)) t

theorem Primitives.compat (d : Primitives A G X) (t : X) :
    follows P₀ A.src A.moves (d.values t) := by
  intro i j f hf x
  obtain ⟨v,hv⟩ := d.prism f hf
  have eq := Canonical.natural_of_direct_sum (d.L j) (d.L i)
    (Canonical.mapH (d.p j).T (d.p i).T (dualMove A f hf) (d.equiv f hf))
    (alongMove A X f hf) (d.shear f hf) (cls (d.p j))
  rw [Canonical.prism_linear (d.p j) (d.p i) (dualMove A f hf) (d.equiv f hf) v hv] at eq
  exact LinearMap.congr_fun (congrFun eq.symm t) x

variable {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
  (m : ℕ) (μ : Integral k J)
local notation "D" => (pieces C T m)
local notation "M" => (multiAction C T m)

/-- The primitive descends to a unique Haar-invariant functional. -/
theorem primitive_unique (d : Primitives M G X) (t : X) :
    ∃! g : Dual k (D).total, g.comp ((M).dst μ.e) = g ∧
      ∀ i (x : invSpace ((M).src i)), g ((D).q i x.val) = d.values t i x :=
  descend C T m μ (d.values t) (d.compat t)

variable [TopologicalSpace X]

def descended (d : Primitives M G X) :
    Form X (Dual k (D).total) X :=
  lifted D μ (M).src (M).moves d.values d.compat (pieces_descend C T m)

theorem descended_read (d : Primitives M G X) {s t : X} (p : Path s t)
    (i : (D).index) (x : invSpace ((M).src i)) :
    Form.read (descended C T m μ d) p ((D).q i x.val) = d.values t i x - d.values s i x :=
  lifted_read D μ (M).src (M).moves d.values d.compat (pieces_descend C T m) p i x

end LeanK6.PeriodMaps.Family
