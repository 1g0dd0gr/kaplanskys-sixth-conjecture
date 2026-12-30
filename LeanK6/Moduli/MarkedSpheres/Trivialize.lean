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

public import LeanK6.Moduli.MarkedSpheres.Full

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
variable [NeZero r] (hm : 2 ≤ m) {C D : Tree m} {x : Stable m r}

theorem choose_scale {a b u : ℂ} (ne : u ≠ 0) (eq : b ^ r = u * a ^ r) :
    ∃ t : ℂ, t ≠ 0 ∧ t ^ r = u ∧ t * a = b := by
  by_cases h : a = 0
  · have v : b = 0 := (pow_eq_zero_iff (NeZero.ne r)).mp (by rw [eq,h,zero_pow (NeZero.ne r),mul_zero])
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos r)
    exact ⟨t,fun e => ne (by rw [← ht,e,zero_pow (NeZero.ne r)]),ht,by rw [h,mul_zero,v]⟩
  have w := mul_ne_zero ne (pow_ne_zero r h)
  have z : b ≠ 0 := fun e => w (by rw [← eq,e,zero_pow (NeZero.ne r)])
  exact ⟨b/a,div_ne_zero z h,by rw [div_pow,eq,mul_div_cancel_right₀ _ (pow_ne_zero r h)],
    div_mul_cancel₀ _ h⟩

theorem trivialize (A : RootCurve m r) (h : x ∈ C.vicinity) (e : A.base = forget x) :
    Nonempty (Arrow hm (standard h) A) := by
  have a : forget x ∈ A.tree.locus := e ▸ A.mem
  have b := Tree.mem_locus.mpr h
  have scale (i : Index m) :
      ∃ t : ℂ, t ≠ 0 ∧ t ^ r = changeAt hm A.tree C (forget x) i * (A.coeff i : ℂ) ∧
        t * A.sectionVal i = localRoot C x i := by
    apply choose_scale (mul_ne_zero (change_ne hm a b i) (A.coeff i).ne_zero)
    rw [local_power h,mul_assoc,A.power,e,change_section hm a b]
  choose t ne p s using scale
  exact ⟨⟨e,t,ne,fun i => (one_mul _).trans (p i),s⟩⟩

theorem realize (A : RootCurve m r) :
    ∃ x : Stable m r, Nonempty (Arrow hm (fromStable x) A) := by
  obtain ⟨x,e⟩ := forget_surjective r A.base
  exact ⟨x,trivialize hm A (around x) e.symm⟩

instance groupoid [Fact (2 ≤ m)] : CategoryTheory.Groupoid (RootCurve m r) :=
  category (Fact.out : 2 ≤ m) r

end RootCurve

end LeanK6.Divisibility.Moduli
end
