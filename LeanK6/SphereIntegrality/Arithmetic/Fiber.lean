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

public import LeanK6.SphereIntegrality.Arithmetic.Lisse
public import LeanK6.SphereIntegrality.Arithmetic.Inertia
public import LeanK6.SphereIntegrality.Arithmetic.WeightZero
public import LeanK6.SphereIntegrality.Arithmetic.WeightOne
public import LeanK6.SphereIntegrality.Arithmetic.Spectra

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Good reduction and companions in common complex coordinates for
the two characteristic-zero coefficient fields. The target ℓ-adic
topology enters through `Lisse`.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Constituent
variable {Γ : Type*} [Group Γ]

/-- A specialization to a compact arithmetic group Δ. The geometric
image is dense in the specified subgroup. q is the reciprocal square
root of the residue cardinality. Each meridian here is pulled back along
a ramified curve, of index m; its local geometric Frobenius is F. -/
structure GoodFiber (s : Set Γ) (m : ℕ) where
  Δ : Type
  [grp : Group Δ]
  [top : TopologicalSpace Δ]
  [compact : CompactSpace Δ]
  [groupTopology : IsTopologicalGroup Δ]
  δ : Γ →* Δ
  G : Subgroup Δ
  into : ∀ g, δ g ∈ G
  dense : (G : Set Δ) ⊆ closure (Set.range δ)
  q : ℝ
  pos : 0 < q
  small : q < 1
  dim : ℕ
  points : ℕ → ℕ
  frob : ∀ n : ℕ, Fin (points n) → Δ
  F : s → Δ
  d : s → ℕ
  normalize : ∀ t : s, δ (t.val^m) * F t = F t * δ (t.val^m) ^ d t

attribute [instance] GoodFiber.grp GoodFiber.top GoodFiber.compact GoodFiber.groupTopology

namespace GoodFiber
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {s : Set Γ} {m : ℕ}
  (D : GoodFiber s m)

def counts (f : D.Δ → ℂ) (n : ℕ) : ℂ :=
  (D.q : ℂ)^(2*D.dim*n) * ∑ z, f (D.frob n z)

/-- The dual of Hom(ρ,θ) occurs on the point-count side, as we
use the inverse eigenvalues on ordinary cohomology. -/
def cross (ρ θ : D.Δ →* End ℂ V) (x : D.Δ) : ℂ :=
  character ρ x * character θ x⁻¹

def reduced (ρ : D.Δ →* End ℂ V) (x : D.Δ) : ℂ := D.cross ρ ρ x - 1

variable [FiniteDimensional ℂ V] {X : Type*} (ρ θ : X → D.Δ →* End ℂ V)

/-- Comparison for ordinary adjoint cohomology in degree one.
The comparison in degree zero will follow from arithmetic twists. -/
structure Comparison : Prop where
  adj : ∀ x, (∀ t : s, ρ x (D.δ (t.val^m)) = 1) →
    ∃ A : Graded D.q,
    (∀ n, 0 < n → A.moment n = D.counts (D.reduced (ρ x)) n) ∧
    A.count 1 = finrank ℂ (Parabolic ((ρ x).comp D.δ) s)

def SameHZero (θ : X → D.Δ →* End ℂ V) : Prop :=
  ∀ x y, finrank ℂ (HZero ((ρ x).comp D.δ) ((ρ y).comp D.δ)) =
    finrank ℂ (HZero ((θ x).comp D.δ) ((θ y).comp D.δ))

/-- The compatibility condition on local Euler factors after pullback
includes the boundary as well as the generic lisse locus. -/
structure Compatible : Prop where
  point : ∀ x n, 0 < n → ∀ z, character (ρ x) (D.frob n z) = character (θ x) (D.frob n z)
  dual : ∀ x n, 0 < n → ∀ z, character (ρ x) (D.frob n z)⁻¹ = character (θ x) (D.frob n z)⁻¹
  localFactor : ∀ x (t : s),
    (stalk (ρ x) _ _ (D.normalize t)).charpoly = (stalk (θ x) _ _ (D.normalize t)).charpoly

end GoodFiber

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
    (s : Set Γ) (m : ℕ) (τ : X → Γ →* End ℂ V)

/-- Arithmetic hypotheses on specialization, Frobenius companions,
local factors, cohomology, and semisimplicity. -/
structure Companions where
  D : GoodFiber s m
  ρ : X → D.Δ →* End ℂ V
  θ : X → D.Δ →* End ℂ V
  source : ∀ x, (ρ x).comp D.δ = τ x
  cont : ∀ x, Lisse σ (θ x)
  pure : ∀ x, (ordinary ((θ x).comp D.G.subtype)).SplitAction
  matchAt : D.Compatible ρ θ
  degreeZero : D.SameHZero ρ θ
  left : D.Comparison ρ
  right : D.Comparison θ

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
