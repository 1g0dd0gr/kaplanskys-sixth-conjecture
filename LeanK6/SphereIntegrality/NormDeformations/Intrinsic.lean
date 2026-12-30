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
public import LeanK6.SphereIntegrality.NormDeformations.CoordinateBounds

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}

def Deriv (D : ClosedHermitianForm Γ X) (f : X → ℝ) (d : Covec D.E) (x : X) : Prop :=
  HasStrictFDerivAt (f ∘ D.c x) d 0

namespace Deriv
variable {x : X} {f g : X → ℝ} {d b : Covec D.E}

theorem cont (h : Deriv D f d x) :
    let _ := D.top
    ContinuousAt f x := by
  let _ := D.top
  dsimp only
  rw [ContinuousAt,← Chart.center D x,tendsto_map'_iff]
  have a := (show HasStrictFDerivAt _ _ _ from h).continuousAt.tendsto
  simp only [Function.comp_apply,D.centre] at a
  exact a

theorem congr (h : Deriv D f d x) :
    let _ := D.top
    f =ᶠ[𝓝 x] g → Deriv D g d x := by
  let _ := D.top
  dsimp only
  intro e
  rw [← Chart.center D x] at e
  exact HasStrictFDerivAt.congr_of_eventuallyEq h (eventually_map.mp e)

theorem unique (h : Deriv D f d x) (e : Deriv D f b x) : d = b :=
  (HasStrictFDerivAt.hasFDerivAt h).unique (HasStrictFDerivAt.hasFDerivAt e)

theorem const (D : ClosedHermitianForm Γ X) (x : X) (t : ℝ) : Deriv D (fun _ => t) 0 x :=
  hasStrictFDerivAt_const t _

theorem add (h : Deriv D f d x) (e : Deriv D g b x) :
    Deriv D (fun y => f y+g y) (d+b) x := HasStrictFDerivAt.add h e

theorem sub (h : Deriv D f d x) (e : Deriv D g b x) :
    Deriv D (fun y => f y-g y) (d-b) x := HasStrictFDerivAt.sub h e

theorem scale (h : Deriv D f d x) (c : ℝ) :
    Deriv D (fun y => c*f y) (c • d) x := HasStrictFDerivAt.const_smul h c

theorem mul (h : Deriv D f d x) (e : Deriv D g b x) :
    Deriv D (fun y => f y*g y) (f x • b + g x • d) x := by
  have q := HasStrictFDerivAt.fun_mul h e
  simp only [Function.comp_apply,D.centre] at q
  exact q

theorem sum {ι : Type} {s : Finset ι} {a : ι → X → ℝ} {l : ι → Covec D.E}
    (h : ∀ i ∈ s, Deriv D (a i) (l i) x) :
    Deriv D (fun y => ∑ i ∈ s, a i y) (∑ i ∈ s, l i) x :=
  HasStrictFDerivAt.fun_sum (A := fun i => a i ∘ D.c x) h

theorem chain (h : Deriv D f d x) {t : ℝ → ℝ} {r : ℝ} (k : HasStrictDerivAt t r (f x)) :
    Deriv D (fun y => t (f y)) (r • d) x := by
  have a : HasStrictDerivAt t r ((f ∘ D.c x) 0) := by simpa only [Function.comp_apply,D.centre]
  exact a.comp_hasStrictFDerivAt 0 h

theorem move [∀ u, Subsingleton (D.chart u).G] {g : Γ} (h : Deriv D f d (g • x)) :
    Deriv D (fun y => f (g • y)) (d.comp (Chart.diff D (g • x) g x 0)) x := by
  obtain ⟨z,k,_,_,e⟩ := Chart.origin D x g
  have h' : HasStrictFDerivAt (f ∘ D.c (g • x)) d (Chart.change D (g • x) g x 0) := by
    rw [z]; exact h
  apply (h'.comp _ k).congr_of_eventuallyEq
  filter_upwards [e] with y hy
  simp only [Function.comp_apply,hy]

theorem in_chart [∀ u, Subsingleton (D.chart u).G] {p : X} {z : D.E} (h : Deriv D f d (D.c p z)) (k : z ∈ ball 0 (D.r p)) :
    HasStrictFDerivAt (f ∘ D.c p) (d.comp (Chart.atPoint D p z)) z := by
  have a := Chart.change_smooth (p := D.c p z) (g := 1) (mem_ball_self (D.pos _)) k
    (by rw [D.centre,one_smul])
  have b : HasStrictFDerivAt (f ∘ D.c (D.c p z)) d (Chart.change D (D.c p z) 1 p z) := by
    rw [Chart.shift_zero]; exact h
  apply (b.comp _ (Chart.at_point k).2).congr_of_eventuallyEq
  filter_upwards [a] with y hy
  simp only [Function.comp_apply,← hy.2.2,one_smul]

end Deriv

end Tilt
end SphereIntegrality
end
