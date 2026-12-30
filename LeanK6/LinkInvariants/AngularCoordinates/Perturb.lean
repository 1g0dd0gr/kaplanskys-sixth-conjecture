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

public import LeanK6.LinkInvariants.AngularCoordinates.Tracks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

open Slabs

theorem preserves_near [Finite C] (n : ℕ) (f : C → ℝ → E3) :
    ∀ᶠ v : C → Fin n → E3 in 𝓝 (fun c => samplesFin (f c) n),
      ∀ c, Preserves (f c) (v c) := by
  refine eventually_all.mpr fun c => ?_
  unfold Preserves
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases p : samplesFin (f c) n i 1 < samplesFin (f c) n j 1
  · have w (i : Fin n) : Continuous (fun v : C → Fin n → E3 => v c i 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        ((continuous_apply i).comp (continuous_apply c))
    exact (((w i).tendsto _).eventually_lt ((w j).tendsto _) p).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (p h).elim

variable [Finite C] {F : C → ℝ → E3} {col : C → D} {L : FramedLink D}

structure Acceptable (F : C → ℝ → E3) (col : C → D) (L : FramedLink D) {n : ℕ} [NeZero n]
    (v : C → Fin n → E3) : Prop where
  polygon : Polygon v
  nearby : ∀ c, NearbyFin (F c) (v c)
  order : ∀ c, Preserves (F c) (v c)
  value : read (v,Tokens.straight C n) polygon.regular polygon.count col = L

theorem perturb [NeZero n] (a : Admissible (sample n F (fun _ _ => vertical)))
    (r : Reads (sample n F (fun _ _ => vertical)) col L) :
    ∃ v : C → Fin n → E3, Acceptable F col L v := by
  let x := fun c => samplesFin (F c) n
  have t : Tendsto (fun v => (v,Tokens.straight C n))
      (𝓝 x) (𝓝 (sample n F (fun _ _ => vertical))) :=
    (continuous_id.prodMk continuous_const).tendsto x
  have d := mem_closure_iff_frequently.mp (dense_xyRegular n x)
  obtain ⟨v,hv,g,k,u,w⟩ := (d.and_eventually ((t.eventually a.eventually).and
    ((t.eventually r).and ((nearbyFin_nhds F).and (preserves_near n F))))).exists
  have y : xyRegular v := hv
  exact ⟨v,⟨g.count,y,g.embedded⟩,u,w,k y g.count⟩

theorem acceptable (h : Calculates F (fun _ _ => vertical) col L) {N : I → ℕ}
    [∀ i, NeZero (N i)] (t : Tendsto N l atTop) :
    ∃ v : ∀ i, C → Fin (N i) → E3, ∀ᶠ i in l, Acceptable F col L (v i) := by
  have d : ∀ᶠ n : ℕ in atTop, ∀ h : NeZero n,
      ∃ v : C → Fin n → E3, Acceptable F col L v := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (k+1)] with j hj hj'
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨a,b⟩ := hk j (by omega)
      exact perturb a b
  have e : ∀ᶠ i in l, ∃ v : C → Fin (N i) → E3, Acceptable F col L v :=
    (t.eventually d).mono fun i p => p (inferInstance : NeZero (N i))
  exact ⟨fun i => Classical.epsilon (fun v : C → Fin (N i) → E3 => Acceptable F col L v),
    e.mono fun _ p => Classical.epsilon_spec p⟩

end LeanK6.Divisibility.Angular
end

