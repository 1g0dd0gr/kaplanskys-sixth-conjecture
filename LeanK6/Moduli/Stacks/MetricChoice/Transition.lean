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

public import LeanK6.Moduli.Stacks.Uniformization.Restriction
public import LeanK6.Moduli.Stacks.GeneralForms.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Uniformization.Normal
open CategoryTheory Topology Set Filter Metric
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {A : Orbifold.Atlas} {D K L : Normal A} {x : A.Orb}

structure Rechart (D K : Normal A) (x : A.Orb) where
  φ : D.E → K.E
  centre : φ 0 = 0
  hol : ContDiffAt ℂ ∞ φ 0
  coords : ∀ᶠ z in 𝓝 0, D.coord x z = K.coord x (φ z)

namespace Rechart
variable (f : Rechart D K x)

theorem change : ∃ q : Change A (D.coord x) (K.coord x) 0, q.φ = f.φ ∧
    ∃ e : D.coord x 0 = K.coord x (q.φ 0), q.base = eqToHom e := by
  obtain ⟨U,u,h⟩ := f.hol.contDiffOn (m := 0) (by simp) (by simp)
  refine ⟨Change.strict (D.coord x) (K.coord x) 0 f.φ U u h.continuousOn
    ((f.hol.differentiableAt (by simp)).restrictScalars ℝ) f.coords,rfl,f.coords.self_of_nhds,rfl⟩

theorem first {z : K.E} (e : z = 0) (a : D.coord x 0 = K.coord x z) :
    D.leg x 0 ≫ A.jump (eqToHom a) = K.leg x z := by
  subst z
  rw [D.leg_zero,K.leg_zero,← A.jump_comp,ref,eqToHom_trans]
  rfl

def branch : Branch D K (𝟭 A.Orb) x where
  point := x
  arrow := 𝟙 x
  φ := f.φ
  centre := f.centre
  hol := f.hol
  nearby := by
    obtain ⟨q,w,e,k⟩ := f.change
    have r : D.leg x 0 ≫ A.jump q.base = K.leg x (q.φ 0) := by
      rw [k]
      exact first (by rw [w,f.centre]) e
    rw [← w]
    filter_upwards [segment_small q.near,q.near] with z m n
    refine ⟨q.arrow z n,?_⟩
    change D.leg x z ≫ A.jump (q.arrow z n) = 𝟙 _ ≫ K.leg x (q.φ z)
    erw [Category.id_comp,← D.leg_add x 0 z,Category.assoc,q.square _ m n,
      ← Category.assoc,r,K.leg_add]

end Rechart

theorem analytic_id_of_rechart (r : ∀ y, Nonempty (Rechart D K y)) :
    D.Analytic K (𝟭 A.Orb) :=
  analytic_iff.mpr ⟨Charted.id _,fun y => (r y).map Rechart.branch⟩

end LeanK6.Divisibility.Uniformization.Normal
end

