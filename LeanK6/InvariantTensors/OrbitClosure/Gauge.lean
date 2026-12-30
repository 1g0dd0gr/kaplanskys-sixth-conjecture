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

public import LeanK6.InvariantTensors.TensorOrbits.Model
public import LeanK6.InvariantTensors.Contractions.Gauge

/-! # Stabilizers and the relative position of two orbits (§5.4) -/
@[expose] public section
noncomputable section
namespace LeanK6.Closure
open LeanK6.IntegralTensors.Orbit

variable {I J k : Type*} [Field k] (d : I → ℕ) (s t : J → List I)

def flip (g : GaugeIndex d → k) (r : GaugeIndex d) :=
  g ⟨r.1,!r.2.1,r.2.2⟩

theorem flip_ok {g : GaugeIndex d → k} (hg : IsGauge d g) : IsGauge d (flip d g) :=
  fun i b => hg i (!b)

theorem flip_mul {g : GaugeIndex d → k} (hg : IsGauge d g) :
    compose d (flip d g) g = identity d k := by
  funext ⟨i,b,j,l⟩
  cases b
  · exact congrArg (fun M => M j l) (hg i false)
  · exact congrArg (fun M => M j l) (hg i false)

theorem mul_flip {g : GaugeIndex d → k} (hg : IsGauge d g) :
    compose d g (flip d g) = identity d k := by
  funext ⟨i,b,j,l⟩
  cases b
  · exact congrArg (fun M => M j l) (hg i true)
  · exact congrArg (fun M => M j l) (hg i true)

variable (x y : Coefficient d s t → k)

theorem cancel {g : GaugeIndex d → k} (hg : IsGauge d g) :
    transformed d s t (transformed d s t x g) (flip d g) = x := by
  rw [transformed_compose,flip_mul d hg,transformed_id]

/-- Orbit of x under the stabilizer of y. -/
def relative : Set (Coefficient d s t → k) :=
  {v | ∃ g, IsGauge d g ∧ transformed d s t y g = y ∧ transformed d s t x g = v}

/-- Each fibre of the simultaneous orbit over the orbit of y is a
translate of the set computed over y. -/
theorem finite_over_orbit (h : (relative d s t x y).Finite)
    (g : GaugeIndex d → k) (hg : IsGauge d g) :
    {v | ∃ w, IsGauge d w ∧ transformed d s t y w = transformed d s t y g ∧
      transformed d s t x w = v}.Finite := by
  apply (h.image fun z => transformed d s t z g).subset
  rintro _ ⟨w,hw,he,rfl⟩
  refine ⟨transformed d s t x (compose d (flip d g) w),
    ⟨_,compose_ok d (flip_ok d hg) hw,?_,rfl⟩,?_⟩
  · rw [← transformed_compose,he,cancel d s t y hg]
  · dsimp only
    rw [← transformed_compose,transformed_compose d s t (transformed d s t x w),
      mul_flip d hg,transformed_id]

/-- Finitely many isomorphism classes inside a stabilizer suffice when
the gauge changes coming from the isomorphisms also fix x. -/
theorem finite_of_classes {T : Type*} [Finite T] (rep : T → GaugeIndex d → k)
    (h : ∀ g, IsGauge d g → transformed d s t y g = y →
      ∃ i u, IsGauge d u ∧ transformed d s t x u = x ∧
        g = compose d (rep i) u) :
    (relative d s t x y).Finite := by
  apply (Set.finite_range fun i => transformed d s t x (rep i)).subset
  rintro _ ⟨g,hg,hy,rfl⟩
  obtain ⟨i,u,_,hu,rfl⟩ := h _ hg hy
  exact ⟨i,by rw [← transformed_compose,hu]⟩

end LeanK6.Closure
