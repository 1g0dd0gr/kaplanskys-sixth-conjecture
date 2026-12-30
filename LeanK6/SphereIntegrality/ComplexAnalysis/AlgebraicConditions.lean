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
public import LeanK6.SphereIntegrality.ComplexAnalysis.ArcOrder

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
variable {x : E} {a b : E → F} {P Q : E → Prop}

theorem Decided.and (a : Decided P x) (b : Decided Q x) :
    Decided (fun y => P y ∧ Q y) x :=
  (a.pair b).map fun t => t.1 ∧ t.2

theorem Decided.not (a : Decided P x) : Decided (fun y => ¬P y) x := a.map Not

theorem Hol.decide_zero [FiniteDimensional ℂ F] (h : Hol a x) :
    Decided (fun y => a y = 0) x := by
  let e : F ≃L[ℂ] (Fin (finrank ℂ F) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm
  let l : Fin (finrank ℂ F) → F →L[ℂ] ℂ := fun i =>
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let f := fun i => l i ∘ a
  have d (y) : a y = 0 ↔ ∀ i, f i y = 0 := by
    rw [← e.injective.eq_iff,map_zero]
    exact funext_iff
  refine ⟨Finset.univ.image f,?_,_,univ_mem,?_⟩
  · intro g k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    exact (Hol.clm _).comp h
  intro y _ z _ k
  exact propext ((d y).trans ((forall_congr' fun i =>
    k _ (Finset.mem_image_of_mem f (Finset.mem_univ i))).trans (d z).symm))

theorem Hol.decide_eq [FiniteDimensional ℂ F] (h : Hol a x) (k : Hol b x) :
    Decided (fun y => a y = b y) x := by
  simpa only [sub_eq_zero] using (h.sub k).decide_zero

theorem Hol.decide_ne [FiniteDimensional ℂ F] (h : Hol a x) (k : Hol b x) :
    Decided (fun y => a y ≠ b y) x := (h.decide_eq k).not

theorem Hol.tensor [FiniteDimensional ℂ G] {u : E → G →L[ℂ] ℂ} (k : Hol u x) (h : Hol a x) :
    Hol (fun y => (u y).smulRight (a y)) x :=
  Hol.of_apply fun v => (k.apply (Hol.const v)).smul h


theorem Decided.all {ι : Type} [Fintype ι] {f : ι → E → Prop} (p : ∀ i, Decided (f i) x) :
    Decided (fun y => ∀ i, f i y) x := by
  suffices ∀ s : Finset ι, Decided (fun y => ∀ i ∈ s, f i y) x by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Decided.const (x := x) True)
  | insert i s h ih =>
    simp only [Finset.mem_insert,or_imp,forall_and,forall_eq]
    exact (p i).and ih

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
