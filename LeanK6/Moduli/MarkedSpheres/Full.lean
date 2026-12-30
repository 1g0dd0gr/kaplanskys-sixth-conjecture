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

public import LeanK6.Moduli.MarkedSpheres.Selection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve
variable [NeZero r] (hm : 2 ≤ m) {C D : Tree m} {x y : Stable m r}

theorem action_injective (h : y ∈ D.vicinity) (g t : Gauge m r)
    (e : rotate g y = rotate t y)
    (a : ∀ k, weightAt hm D g k = weightAt hm D t k) : g = t := by
  let z := t⁻¹ * g
  have b : rotate z y = y := by
    rw [show z = t⁻¹ * g from rfl,rotate_mul,e,← rotate_mul,inv_mul_cancel,rotate_one]
  have w : z = 1 := by
    apply Tree.fixed_injective hm (reconstruct_coord y).symm b (rotate_one _)
    intro k
    rw [weight_agree hm (around y) h z b,weight_agree hm (around y) h 1 (rotate_one _)]
    change weightAt hm D (t⁻¹ * g) k = _
    rw [weight_mul,a,← weight_mul,inv_mul_cancel]
  exact (inv_mul_eq_one.mp w).symm

theorem lift_unique (h : x ∈ C.vicinity) (k : y ∈ D.vicinity)
    {g t : Gauge m r} (a : rotate g y = x) (b : rotate t y = x)
    (e : lift hm h k g a = lift hm h k t b) : g = t := by
  apply action_injective hm k g t (a.trans b.symm)
  intro i
  have f := congrArg (fun f => f.scale i) e
  exact Subtype.ext (Units.ext (mul_left_cancel₀ (rescale_ne hm (belongs k a) h i) f))

theorem lift_surjective (h : x ∈ C.vicinity) (k : y ∈ D.vicinity)
    (f : Arrow hm (standard h) (standard k)) :
    ∃ (g : Gauge m r) (a : rotate g y = x), lift hm h k g a = f := by
  obtain ⟨z,b⟩ := orbit_iff.mpr (show forget y = forget x from f.eq)
  let t := lift hm h k z b
  have e (i : Index m) : t.scale i ^ r = f.scale i ^ r :=
    mul_left_cancel₀ ((standard h).coeff i).ne_zero ((t.linear i).trans (f.linear i).symm)
  choose v hv using fun i => phase_lift (e i)
  have unused (S : Cut m) (n : S.val ∉ (reconstruct y).vertices) : v (.inr S) = 1 := by
    let i : Index m := .inr S
    have nz : (standard k).sectionVal i ≠ 0 := (S.zero k).not.mpr n
    have m := (f.sections i).trans (t.sections i).symm
    have g := mul_right_cancel₀ nz m
    exact Subtype.ext (Units.ext (mul_right_cancel₀ (t.ne i)
      ((hv i).trans (g.trans (one_mul _).symm))))
  obtain ⟨w,fix,hw⟩ := Tree.fixed_onto hm (reconstruct_coord y).symm v unused
  have a : rotate (z*w) y = x := by rw [rotate_mul,fix,b]
  refine ⟨z*w,a,Arrow.ext fun i => ?_⟩
  rw [← lift_comp hm h k k b fix a]
  change t.scale i * (rescale hm D D y i * (weightAt hm D w i).val.val) = _
  rw [rescale_self,one_mul,weight_agree hm k (around y) w fix,hw,mul_comm,hv]

end RootCurve

end LeanK6.Divisibility.Moduli
end
