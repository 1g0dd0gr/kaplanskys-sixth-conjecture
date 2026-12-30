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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A uniform tensor defect from the opposite pairing

This is the finite-dimensional duality step in §6.1. Testing a tensor
trace on a pair of minimizing unit vectors turns lower estimates on the
opposite multiplication and the three coarse trace comparisons into
a two-sided estimate on the original product. All estimates concern
finite-stage norms. The power-limit construction is separate.
-/

noncomputable section
namespace LeanK6.Power
open Module LeanK6.Orthogonal

variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {w : AddValuation K (WithTop ℝ)} {s : X → WithTop ℝ} {t : Y → WithTop ℝ}
    {r : Z → WithTop ℝ}

/-- Nonzero functionals have unit test vectors even without an a priori
nonzero-space assumption. -/
theorem test_unit [FiniteDimensional K X] (h : IsNorm w s) (B : ScalarBalls w)
    (hw : Function.Surjective w) (f : Dual K X) (hf : dual w s f ≠ ⊤) :
    ∃ x, s x = 0 ∧ w (f x) = dual w s f := by
  have hne : f ≠ 0 := mt ((h.dual_norm B hw).top f).mpr hf
  haveI : Nontrivial X := by
    rcases subsingleton_or_nontrivial X with hs|hs
    · apply False.elim
      apply hne
      ext x
      rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]
    exact hs
  exact (h.dual_minimum B hw f).1

/-- Test the dual norm on a tensor of two minimizing rows and apply the trace identity to
the tensor of opposite maps. -/
theorem tensor_dual_bound [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (hs : IsNorm w s) (ht : IsNorm w t) (hr : IsNorm w r)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (p : X → Y → Z) (C : WithTop ℝ) (hp : ∀ x y, s x + t y ≤ C + r (p x y))
    (f : Dual K X) (g : Dual K Y) (F : Dual K Z) (h : ∀ x y, F (p x y) = f x * g y) :
    dual w r F ≤ C + (dual w s f + dual w t g) := by
  by_cases hf : dual w s f = ⊤
  · rw [hf,WithTop.top_add,WithTop.add_top]; exact le_top
  by_cases hg : dual w t g = ⊤
  · rw [hg,WithTop.add_top,WithTop.add_top]; exact le_top
  obtain ⟨x,hx,he⟩ := test_unit hs B hw f hf
  obtain ⟨y,hy,he'⟩ := test_unit ht B hw g hg
  have hp' := hp x y
  rw [hx,hy,zero_add] at hp'
  have hxy := hr.dual_le B hw F (p x y)
  rw [h,w.map_mul,he,he'] at hxy
  calc
    _ = dual w r F + 0 := (add_zero _).symm
    _ ≤ dual w r F + (C + r (p x y)) := add_le_add_right hp' _
    _ = C + (dual w r F + r (p x y)) := add_left_comm _ _ _
    _ ≤ _ := add_le_add_right hxy _

/-- The dual test gives the upper bound for rough multiplicativity by comparing the two
input columns and the output product. -/
theorem tensor_four_cost [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (hs : IsNorm w s) (ht : IsNorm w t) (hr : IsNorm w r)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (p : X → Y → Z) (C : ℝ) (hp : ∀ x y, s x + t y ≤ (C : WithTop ℝ) + r (p x y))
    (f : Dual K X) (g : Dual K Y) (F : Dual K Z) (h : ∀ x y, F (p x y) = f x * g y)
    (a b z : WithTop ℝ) (ha : dual w s f ≤ C+a) (hb : dual w t g ≤ C+b)
    (hz : z ≤ C + dual w r F) :
    z ≤ ((4*C : ℝ) : WithTop ℝ) + (a+b) := by
  have hdual := tensor_dual_bound hs ht hr B hw p C hp f g F h
  have hsum := add_le_add ha hb
  rw [add_add_add_comm] at hsum
  apply hz.trans
  calc
    _ ≤ (C : WithTop ℝ) + ((C : WithTop ℝ) + ((C+C : WithTop ℝ) + (a+b))) :=
      add_le_add_right (hdual.trans (add_le_add_right hsum _)) _
    _ = _ := by
      rw [show 4*C = C+(C+(C+C)) by linarith]
      simp only [WithTop.coe_add,add_assoc]

/-- A real-valued defect, provided the three columns are nonzero
and the lower tensor estimate is given. -/
theorem tensor_defect [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Z]
    (hs : IsNorm w s) (ht : IsNorm w t) (hr : IsNorm w r)
    (B : ScalarBalls w) (hw : Function.Surjective w)
    (p : X → Y → Z) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ x y, s x + t y ≤ (C : WithTop ℝ) + r (p x y))
    (f : Dual K X) (g : Dual K Y) (F : Dual K Z) (h : ∀ x y, F (p x y) = f x * g y)
    (a b z : ℝ) (ha : dual w s f ≤ (C : WithTop ℝ)+a) (hb : dual w t g ≤ (C : WithTop ℝ)+b)
    (hz : (z : WithTop ℝ) ≤ C + dual w r F) (hl : a+b ≤ C+z) :
    |z-(a+b)| ≤ 4*C := by
  have hu := tensor_four_cost hs ht hr B hw p C hp f g F h a b z ha hb hz
  rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hu
  rw [abs_le]
  constructor <;> linarith

end LeanK6.Power
