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

public import LeanK6.LinkInvariants.ProjectionChange.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


variable {L : C1Link C E3} (V : LinkApprox.Framing L)
variable [TopologicalSpace I] {F : I → E3 → E3} {A : I → E3 → End3}

def imageCore (L : C1Link C E3) (F : I → E3 → E3) (i : I) (c : C) :=
  F i ∘ L.curve c

def imageVector (V : LinkApprox.Framing L) (A : I → E3 → End3) (i : I) (c : C) (t : ℝ) :=
  A i (L.curve c t) (V.vector c t)

omit [TopologicalSpace I] in
theorem image_periodic (A : I → E3 → End3) (i : I) (c : C) :
    Periodic (imageVector V A i c) 1 := by
  intro t
  simp only [imageVector,L.periodic c t,V.periodic c t]

theorem family_map
    (inc : ∀ i c d s t, F i (L.curve c s) = F i (L.curve d t) → L.curve c s = L.curve d t)
    (lin : ∀ i c t, Injective (A i (L.curve c t)))
    (df : ∀ i c t, HasFDerivAt (F i) (A i (L.curve c t)) (L.curve c t))
    (cf : ∀ c, Continuous (fun y : I × ℝ => F y.1 (L.curve c y.2)))
    (ca : ∀ c, Continuous (fun y : I × ℝ => A y.1 (L.curve c y.2))) :
    Family (imageCore L F) (imageVector V A) := by
  have m (i : I) (c : C) (t : ℝ) : HasDerivAt (imageCore L F i c)
      (A i (L.curve c t) (deriv (L.curve c) t)) t :=
    (df i c t).comp_hasDerivAt t ((L.smooth c).differentiable one_ne_zero t).hasDerivAt
  refine Family.of_deriv (fun i c => (L.periodic c).comp _) (image_periodic V A)
    (fun i c d s t r => L.embedded _ _ _ _ (inc i c d s t r)) cf
    (fun c => (ca c).clm_apply ((V.smooth c).continuous.comp continuous_snd))
    (fun i c t => (m i c t).differentiableAt) (fun c => ?_) (fun i c t => ?_)
  · simp only [fun i t => (m i c t).deriv]
    exact (ca c).clm_apply ((L.smooth c).continuous_deriv_one.comp continuous_snd)
  rw [(m i c t).deriv]
  exact preserves_independent (lin i c t) (V.transverse c t)

theorem affine_family (H : I → End3) (b : I → E3) (ch : Continuous H) (cb : Continuous b)
    (u : ∀ i, Injective (H i)) :
    Family (fun i c t => H i (L.curve c t) + b i)
      (fun i c t => H i (V.vector c t)) := by
  exact family_map V (F:=fun i x => H i x + b i) (A:=fun i _ => H i)
    (fun i _ _ _ _ e => u i (add_right_cancel e)) (fun i _ _ => u i)
    (fun i _ _ => (H i).hasFDerivAt.add_const _)
    (fun c => ((ch.comp continuous_fst).clm_apply ((L.smooth c).continuous.comp continuous_snd)).add
      (cb.comp continuous_fst)) (fun _ => ch.comp continuous_fst)

theorem affine_iff [Finite C] {B : End3} (b : E3) (p : 0 < B.toLinearMap.det)
    (col : C → D) (d : FramedLink D) :
    Calculates (fun c t => B (L.curve c t) + b) (fun c t => B (V.vector c t)) col d ↔
      Calculates L.curve V.vector col d := by
  obtain ⟨H,h,a,e,m⟩ := linear_path p
  have w := affine_family V H (fun t => t.val • b) h (by fun_prop) m
  simpa [a,e] using w.equivalent 1 0 col d

end LeanK6.Divisibility.StereoChange
end

