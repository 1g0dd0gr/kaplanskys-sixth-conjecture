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
public import LeanK6.SphereIntegrality.FamiliesOfForms.FittedGradient

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

def foot (x : E) := (x,(0:ℂ))

theorem foot_hol (x : E) : Hol foot x := (Hol.id _).prod (Hol.const _)

theorem foot_domain (h : x ∈ ball p Z.δ) : foot x ∈ Z.domain := ⟨h,mem_ball_self Z.rpos⟩

theorem base (h : x ∈ ball p Z.δ) : x ∈ D.U := by
  simpa only [foot,q,shift_zero] using (inside_domain (foot_domain h)).1

theorem base_regular (h : x ∈ ball p Z.δ) (m : x ∈ D.good) : foot x ∈ Z.regular :=
  ⟨foot_domain h,by rw [foot,q,shift_zero]; exact m,shift_hol _ _⟩

def H₀ (Z : D.Cylinder p) : FieldValues E E := Z.values ∘ foot

def function (Z : D.Cylinder p) : A.Values ℂ := fun y i => Z.H₀ y (A.ξ y i)

theorem base_ident (Z : D.Cylinder p) : Z.q ∘ foot = id := funext (shift_zero Z.v)

variable [FiniteDimensional ℂ E]

theorem base_potential (h : x ∈ ball p Z.δ) (m : x ∈ D.good) : PotentialAt A id Z.H₀ x := by
  have l := base_regular h m
  have v := pull_value l.2 (foot_hol x) (potential l)
  rw [Z.base_ident] at v
  exact v

theorem base_deriv (h : x ∈ ball p Z.δ) (m : x ∈ D.good)
    {a : E → FormSpace E} (c : ContinuousAt a x) (l : ∀ᶠ y in 𝓝 x, a y ∈ A.support y) :
    HasFDerivAt (fun y => Z.H₀ y (a y)) (a x) x := by
  simpa only [fderiv_id,ContinuousLinearMap.comp_id] using (base_potential h m a c l)

theorem base_bound (h : x ∈ ball p Z.δ) (m : x ∈ D.good) :
    Limited A id Z.H₀ x (3*Z.M*‖x-p‖) := by
  have t : Tendsto (fun z : ℂ => Z.C * ‖z‖ + 3*Z.M*‖foot x - (p,z)‖)
      (𝓝[≠] 0) (𝓝 (3*Z.M*‖x-p‖)) := by
    have c : Continuous (fun z : ℂ => Z.C * ‖z‖ + 3*Z.M*‖foot x - (p,z)‖) := by fun_prop
    simpa [foot,Prod.norm_def] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  intro w k
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 Z.rpos)]
    with z n d
  obtain ⟨v,l⟩ := Z.central_values d n
  apply growth v (base_regular h m) l w
  rw [foot,q,shift_zero]
  exact k

theorem along_deriv {y : ℂ → E} {w : ℂ → FormSpace E}
    (h : y z ∈ ball p Z.δ) (m : y z ∈ D.good) (k : Hol y z) (c : ContinuousAt w z)
    (e : ∀ᶠ s in 𝓝 z, w s ∈ A.support (y s)) :
    HasDerivAt (fun s => Z.H₀ (y s) (w s)) (w z (deriv y z)) z := by
  have l := pull_value (D := D) (q := id) (a := y) (z := z) ⟨m,Hol.id _⟩ k (base_potential h m)
  have d := l w c e
  rw [Function.id_comp] at d
  exact d.hasDerivAt

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
