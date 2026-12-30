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

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Profinite completion as a closed subgroup of the product of finite quotients. Its
universal property extends the source representations.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Prof
universe u
variable (Γ : Type u) [Group Γ]

structure Place where
  N : Subgroup Γ
  [normal : N.Normal]
  [fin : Finite (Γ ⧸ N)]

attribute [instance] Place.normal Place.fin
variable {Γ} (A : Place Γ)
def Coord := Γ ⧸ A.N
instance : Group (Coord A) := inferInstanceAs (Group (Γ ⧸ A.N))
instance : TopologicalSpace (Coord A) := ⊥
instance : DiscreteTopology (Coord A) := discreteTopology_bot _
instance : Finite (Coord A) := A.fin

def proj : Γ →* Coord A := QuotientGroup.mk' A.N
variable (Γ)
abbrev Product := (B : Place Γ) → Coord B
def points : Γ →* Product Γ where
  toFun g A := proj A g
  map_one' := funext fun A => map_one (proj A)
  map_mul' g h := funext fun A => map_mul (proj A) g h
abbrev Completion := ↥(points Γ).range.topologicalClosure
def iota : Γ →* Completion Γ :=
  (points Γ).codRestrict (points Γ).range.topologicalClosure
    (fun g => (points Γ).range.le_topologicalClosure ⟨g,rfl⟩)

instance instCompact : CompactSpace (Completion Γ) :=
  isCompact_iff_compactSpace.mp (points Γ).range.isClosed_topologicalClosure.isCompact

theorem dense : DenseRange (iota Γ) := by
  intro x
  rw [closure_subtype]
  refine closure_mono ?_ x.property
  rintro _ ⟨g,rfl⟩
  exact ⟨iota Γ g,⟨g,rfl⟩,rfl⟩

variable {Γ} {F : Type*} [Group F] [Finite F] [TopologicalSpace F]

theorem extends_finite (ρ : Γ →* F) :
    ∃ r : Completion Γ →* F, Continuous r ∧ r.comp (iota Γ) = ρ := by
  let A : Place Γ := { N := ρ.ker, fin := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).symm.toEquiv }
  let f : Coord A →* F := QuotientGroup.lift ρ.ker ρ le_rfl
  let e : Completion Γ →* Coord A :=
    (Pi.evalMonoidHom Coord A).comp (points Γ).range.topologicalClosure.subtype
  have he : Continuous e := (continuous_apply A).comp continuous_subtypeVal
  exact ⟨f.comp e, (continuous_of_discreteTopology (f:=f)).comp he,by ext g; rfl⟩

end Prof
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
