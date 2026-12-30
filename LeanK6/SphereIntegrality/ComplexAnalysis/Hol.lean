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
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.HasPrimitives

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
open Metric Set Module
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]

def Hol (f : E → F) (x : E) := ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y

variable {x : E} {f : E → F} {u : Set E} {g : F → G} {a b : E → ℂ}

namespace Hol

theorem near (h : Hol f x) : ∀ᶠ y in 𝓝 x, Hol f y := h.eventually_nhds
theorem diff (h : Hol f x) : DifferentiableAt ℂ f x := h.self_of_nhds
theorem cont (h : Hol f x) : ContinuousAt f x := h.diff.continuousAt
theorem openSet (f : E → F) : IsOpen {x | Hol f x} := isOpen_iff_mem_nhds.mpr (fun _ h => Hol.near h)
theorem of_on (h : DifferentiableOn ℂ f u) (k : u ∈ 𝓝 x) : Hol f x :=
  (eventually_eventually_nhds.mpr k).mono fun _ e => h.differentiableAt e
theorem congr {f' : E → F} (h : Hol f x) (e : f =ᶠ[𝓝 x] f') : Hol f' x :=
  (h.and e.eventually_nhds).mono fun _ k => k.1.congr_of_eventuallyEq (EventuallyEq.symm k.2)
theorem comp (h : Hol g (f x)) (e : Hol f x) : Hol (g ∘ f) x :=
  (e.and (e.cont.eventually h)).mono fun y k => k.2.comp y k.1

theorem comp_of_eq {z : F} (h : Hol g z) (e : Hol f x) (m : f x = z) : Hol (g ∘ f) x := by
  subst z; exact h.comp e

theorem const (v : F) : Hol (fun _ : E => v) x := .of_forall fun _ => by fun_prop
theorem id (x : E) : Hol (fun y => y) x := .of_forall fun _ => by fun_prop
theorem fst {z : E × F} : Hol Prod.fst z := .of_forall fun _ => by fun_prop
theorem snd {z : E × F} : Hol Prod.snd z := .of_forall fun _ => by fun_prop
theorem clm (L : E →L[ℂ] F) : Hol L x := .of_forall fun _ => L.differentiableAt

theorem prod {q : E → G} (h : Hol f x) (k : Hol q x) : Hol (fun y => (f y,q y)) x :=
  (h.and k).mono fun _ e => e.1.prodMk e.2

theorem add {q : E → F} (h : Hol f x) (k : Hol q x) : Hol (fun y => f y+q y) x :=
  (h.and k).mono fun _ e => e.1.add e.2

theorem neg (h : Hol f x) : Hol (fun y => -f y) x := h.mono fun _ e => e.neg

theorem sub {q : E → F} (h : Hol f x) (k : Hol q x) : Hol (fun y => f y-q y) x :=
  (h.and k).mono fun _ e => e.1.sub e.2

theorem smul (h : Hol a x) (k : Hol f x) : Hol (fun y => a y • f y) x :=
  (h.and k).mono fun _ e => e.1.smul e.2

theorem mul (h : Hol a x) (k : Hol b x) : Hol (fun y => a y*b y) x :=
  (h.and k).mono fun _ e => e.1.mul e.2

theorem pow (h : Hol a x) (n : ℕ) : Hol (fun y => a y ^ n) x :=
  h.mono fun _ e => e.pow _

theorem inv (h : Hol a x) (k : a x ≠ 0) : Hol (fun y => (a y)⁻¹) x :=
  (h.and (h.cont.eventually_ne k)).mono fun _ e => e.1.inv e.2

theorem div (h : Hol a x) (k : Hol b x) (l : b x ≠ 0) : Hol (fun y => a y / b y) x :=
  by simpa only [div_eq_mul_inv] using h.mul (k.inv l)

theorem apply {L : E → F →L[ℂ] G} (h : Hol L x) (k : Hol f x) :
    Hol (fun y => L y (f y)) x :=
  (h.and k).mono fun _ e => e.1.clm_apply e.2

theorem sum {ι : Type} {s : Finset ι} {f : ι → E → F} (h : ∀ i ∈ s, Hol (f i) x) :
    Hol (fun y => ∑ i ∈ s, f i y) x :=
  ((eventually_all_finset s).mpr h).mono fun _ k => DifferentiableAt.fun_sum k

theorem product {ι : Type} {s : Finset ι} {f : ι → E → ℂ} (h : ∀ i ∈ s, Hol (f i) x) :
    Hol (fun y => ∏ i ∈ s, f i y) x :=
  by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact const _
    | insert i s e ih =>
      simp only [Finset.prod_insert e]
      exact (h i (by simp)).mul (ih (fun _ a => h _ (Finset.mem_insert_of_mem a)))

end Hol

omit [NormedSpace ℂ E] in
theorem circ_cont {f : E × ℂ → F} {c : ℂ} {R : ℝ} (a : 0 ≤ R)
    (h : ∀ w ∈ sphere c R, ∀ᶠ p in 𝓝 (x,w), ContinuousAt f p) :
    ContinuousAt (fun y => ∮ w in C(c, R), f (y,w)) x := by
  have k := (isCompact_sphere c R).eventually_forall_of_forall_eventually
    (P := fun y w => ContinuousAt f (y,w)) h
  apply TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn
    (f := fun y w => f (y,w)) (g := fun w => f (x,w)) a
  · exact k.mono fun y e w hw =>
      ((e w hw).comp (f := fun t => (y,t)) (by fun_prop)).continuousWithinAt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε e
  apply (isCompact_sphere c R).eventually_forall_of_forall_eventually
  intro w hw
  have t : ContinuousAt (fun p : E × ℂ => f (x,p.2)) (x,w) :=
    (h w hw).self_of_nhds.comp (f := fun p : E × ℂ => (x,p.2)) (by fun_prop)
  exact (t.dist (h w hw).self_of_nhds).eventually (gt_mem_nhds (by simpa using e))

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
