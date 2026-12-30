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

public import LeanK6.LinkInvariants.RadialProjection.Switches

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

def low (P : Leg m → ℝ → E3) (i : Fin m) := P (fall i) (-(1/4))
def high (P : Leg m → ℝ → E3) (i : Fin m) := P (fall i) (1/4)

structure Joined (g : Equiv.Perm (Fin m)) (P : Leg m → ℝ → E3) : Prop where
  lower : ∀ i, P (rise i) (-(1/4)) = low P i
  upper : ∀ i, P (rise i) (1/4) = high P (g i)

theorem Joined.bot (h : Joined g P) (A : Leg m) : P A (-(1/4)) = low P (botIndex A) := by
  cases A
  · exact h.lower _
  · rfl

theorem Joined.top (h : Joined g P) (A : Leg m) : P A (1/4) = high P (topIndex g A) := by
  cases A
  · exact h.upper _
  · rfl

variable {U : J → I} {S T : J → ℝ}

theorem neg_skew (r : ℝ) (v : E3) : (-skew r) v = -skew r v := rfl

theorem bottom_free (h : Thin b ε es) (r : Tracks l F (arc b ε))
    (f : ∀ᶠ i in l, Joined g (F i)) (i : Fin m) (p : Tendsto U k l)
    (s : Tendsto S k (𝓝 (-(1/4)))) (t : Tendsto T k (𝓝 (-(1/4)))) :
    ∀ᶠ j in k, S j ∈ core → T j ∈ core →
      F (U j) (fall i) (T j) 0 < F (U j) (rise i) (S j) 0 := by
  have v := tip_bot h.smooth ε i
  obtain ⟨a,b,d,q⟩ := r (rise i) _ _ v.1
  obtain ⟨x,y,z,w⟩ := r (fall i) (-(1/4)) (-skew 0) (by simpa using v.2)
  filter_upwards [p.eventually f,p.eventually q,p.eventually w,
    s.eventually (isOpen_Ioo.eventually_mem d),t.eventually (isOpen_Ioo.eventually_mem z)]
    with j hj qj wj sj tj u e
  have u := qj d sj u.1
  have v := wj z tj e.1
  simp only [comp_apply,neg_skew,skew_apply,zero_mul,add_zero,hj.lower,low] at u v
  linarith only [u,v]

theorem top_free (h : Thin b ε es) (r : Tracks l F (arc b ε))
    (f : ∀ᶠ i in l, Joined g (F i)) (i : Fin m) (p : Tendsto U k l)
    (s : Tendsto S k (𝓝 (1/4))) (t : Tendsto T k (𝓝 (1/4))) :
    ∀ᶠ j in k, S j ∈ core → T j ∈ core →
      F (U j) (fall (g i)) (T j) 0 < F (U j) (rise i) (S j) 0 := by
  have v := tip_top h.smooth ε i
  obtain ⟨a,b,d,q⟩ := r (rise i) (1/4) (-skew 0) (by simpa using v.1)
  obtain ⟨x,y,z,w⟩ := r (fall (g i)) _ _ v.2
  filter_upwards [p.eventually f,p.eventually q,p.eventually w,
    s.eventually (isOpen_Ioo.eventually_mem d),t.eventually (isOpen_Ioo.eventually_mem z)]
    with j hj qj wj sj tj u e
  have u := qj sj d u.2
  have v := wj tj z e.2
  simp only [comp_apply,neg_skew,skew_apply,zero_mul,add_zero,hj.upper,high] at u v
  linarith only [u,v]

end LeanK6.Divisibility.Radial
end

