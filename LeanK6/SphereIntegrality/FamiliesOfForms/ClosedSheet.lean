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
public import LeanK6.SphereIntegrality.FamiliesOfForms.RegularRoot
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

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

def CurlFree (w : E → FormSpace E) (x : E) :=
  ∀ u v, fderiv ℂ w x u v = fderiv ℂ w x v u

theorem poincare {w : E → FormSpace E} {U : Set E} (c : Convex ℝ U) (o : IsOpen U)
    (h : ∀ y ∈ U, Hol w y) (r : ∀ y ∈ U, CurlFree w y) :
    ∃ f : E → ℂ, ∀ y ∈ U, HasFDerivAt f (w y) y := by
  obtain ⟨f,a⟩ := c.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    (fun y m => ((h y m).diff.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (fun y m u _ v _ => r y m u v)
  exact ⟨f,fun y m => (a y m).hasFDerivAt (o.mem_nhds m)⟩

variable [FiniteDimensional ℂ E]
namespace Data
variable {D : Data A} {w : E → FormSpace E}

theorem from_exact (m : x ∈ D.good) (k : A.ExactAt x)
    (c : ContinuousAt w x) (t : ∀ᶠ y in 𝓝 x, w y ∈ A.support y) :
    ∃ f, ∀ᶠ y in 𝓝 x, HasFDerivAt f (w y) y := by
  obtain ⟨i,e⟩ := support_mem.mp t.self_of_nhds
  obtain ⟨f,p,q⟩ := k i
  have u : Hol f x := q.mono fun _ h => h.elim fun _ a => a.differentiableAt
  have a : ∀ᶠ y in 𝓝 x, fderiv ℂ f y ∈ A.support y :=
    q.mono fun y b => b.elim fun j l => support_mem.mpr ⟨j,l.fderiv.symm⟩
  have l := (branches m).split.eq u.deriv.cont c a t (p.fderiv.trans e)
  refine ⟨f,?_⟩
  filter_upwards [l,u] with y b d
  rw [← b]
  exact d.hasFDerivAt

theorem closed (m : x ∈ D.good) (a : Hol w x)
    (t : ∀ᶠ y in 𝓝 x, w y ∈ A.support y) : CurlFree w x := by
  intro u v
  have b (i j) : ContinuousAt (fun y => fderiv ℂ w y i j) x :=
    (a.deriv.cont.clm_apply continuousAt_const).clm_apply continuousAt_const
  by_contra n
  obtain ⟨y,k,l,d,e,p⟩ := ((D.hol.reg x (D.mem m)).and_eventually
    ((D.open_good.eventually_mem m).and (a.near.and (t.eventually_nhds.and
      (separated (b u v).tendsto (b v u).tendsto n))))).exists
  obtain ⟨f,q⟩ := from_exact l k d.cont e
  exact p (second_derivative_symmetric_of_eventually q d.diff.hasFDerivAt u v)

theorem primitive (m : x ∈ D.good) (c : ContinuousAt w x)
    (t : ∀ᶠ y in 𝓝 x, w y ∈ A.support y) : ∃ f, ∀ᶠ y in 𝓝 x, HasFDerivAt f (w y) y := by
  have r := (branches m).hol c t
  obtain ⟨R,p,u⟩ := Metric.eventually_nhds_iff_ball.mp
    ((D.open_good.eventually_mem m).and (r.near.and t.eventually_nhds))
  obtain ⟨f,j⟩ := poincare (convex_ball _ _) isOpen_ball (fun _ h => (u _ h).2.1)
    (fun y h => closed (u y h).1 (u y h).2.1 (u y h).2.2)
  exact ⟨f,(isOpen_ball.eventually_mem (mem_ball_self p)).mono j⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {z : F} {q : F → E} {a : F → FormSpace E}

omit [FiniteDimensional ℂ F] in
theorem pull_primitive (m : q z ∈ D.good) (h : Hol q z) (c : ContinuousAt a z)
    (t : ∀ᶠ y in 𝓝 z, a y ∈ A.support (q y)) :
    ∃ f, ∀ᶠ y in 𝓝 z, HasFDerivAt f ((a y).comp (fderiv ℂ q y)) y := by
  obtain ⟨i,e⟩ := support_mem.mp t.self_of_nhds
  obtain ⟨f,r⟩ := primitive (w := A.localξ (q z) i) m (localξ_cont (D.mem m) _)
    (.of_forall fun _ => A.support_self _ _)
  have b := ((branches m).comp h).split.eq
    ((localξ_cont (D.mem m) i).comp (f := q) h.cont) c
    (.of_forall fun _ => A.support_self _ _) t ((A.localξ_self _ _).trans e)
  refine ⟨f ∘ q,?_⟩
  filter_upwards [b,h.cont.eventually r,h] with y l u v
  rw [← l]
  exact u.comp y v.hasFDerivAt

theorem integrate {U : Set F} (o : IsOpen U) (cv : Convex ℝ U)
    (m : MapsTo q U D.good) (h : ∀ y ∈ U, Hol q y) (c : ContinuousOn a U)
    (t : ∀ y ∈ U, a y ∈ A.support (q y)) :
    ∃ f, ∀ y ∈ U, HasFDerivAt f ((a y).comp (fderiv ℂ q y)) y := by
  let g := fun y => (a y).comp (fderiv ℂ q y)
  have r (y) (b : y ∈ U) : ∃ f, ∀ᶠ z in 𝓝 y, HasFDerivAt f (g z) z :=
    pull_primitive (m b) (h y b) (c.continuousAt (o.mem_nhds b)) ((o.eventually_mem b).mono t)
  have j (y) (b : y ∈ U) : Hol g y := by
    obtain ⟨f,p⟩ := r y b
    exact (Hol.deriv (f := f) (p.mono fun _ d => d.differentiableAt)).congr
      (p.mono fun _ d => d.fderiv)
  refine poincare cv o j fun y b => ?_
  obtain ⟨f,p⟩ := r y b
  exact second_derivative_symmetric_of_eventually p (j y b).diff.hasFDerivAt

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
