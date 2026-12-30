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

public import LeanK6.Rigidity.Cohomology.Atlas.Free

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The normalized four-point open moduli space and a nonzero tangent frame. We compute
their fundamental groups in coordinates. A path crosses at the left real interval and
returns in (0,1) for the positive zero-loop. The positive one-loop uses the opposite
order at the two intervals to the right of zero.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {S : Set ℂ} {G J : Type*} [Group G]


namespace Punctures
def plane : Set ℂ := {z | z ≠ 0 ∧ z ≠ 1}
def punctured : Set ℂ := {z | z ≠ 0}

def cuts : Option Bool → Set ℝ
  | none => Ioo 0 1
  | some false => Iio 0
  | some true => Ioi 1

def center : Option Bool → ℝ
  | none => 1 / 2
  | some false => -1
  | some true => 2

def two : Slits plane (Option Bool) where
  cut := cuts
  center := center
  open_cut
    | none => isOpen_Ioo
    | some false => isOpen_Iio
    | some true => isOpen_Ioi
  convex
    | none => convex_Ioo _ _
    | some false => convex_Iio _
    | some true => convex_Ioi _
  mem := by rintro (_|(_|_)) <;> norm_num [center,cuts]
  unique := by
    rintro (_|(_|_)) (_|(_|_)) z hi hj <;>
      simp [cuts] at hi hj ⊢ <;> linarith
  covered := by
    intro z
    by_cases hi : z.im = 0
    · simp only [plane,mem_setOf,Complex.ext_iff,Complex.zero_re,Complex.one_re,Complex.zero_im,
        Complex.one_im,hi,not_true_eq_false,and_true,ne_eq,false_or]
      constructor
      · rintro ⟨h0,h1⟩
        rcases lt_or_gt_of_ne h0 with h0|h0
        · exact ⟨some false,h0⟩
        rcases lt_or_gt_of_ne h1 with h1|h1
        · exact ⟨none,h0,h1⟩
        exact ⟨some true,h1⟩
      · rintro ⟨_|(_|_),hz⟩ <;> simp [cuts] at hz <;> constructor <;> linarith
    · simp [plane,ne_eq,Complex.ext_iff,hi]

def rays : Option Unit → Set ℝ
  | none => Ioi 0
  | some _ => Iio 0

def one : Slits punctured (Option Unit) where
  cut := rays
  center := fun i => i.elim 1 (fun _ => -1)
  open_cut
    | none => isOpen_Ioi
    | some _ => isOpen_Iio
  convex
    | none => convex_Ioi _
    | some _ => convex_Iio _
  mem := by rintro (_|_) <;> norm_num [rays,Option.elim]
  unique := by
    rintro (_|_) (_|_) z hi hj <;> simp [rays] at hi hj ⊢ <;> linarith
  covered := by
    intro z
    by_cases hi : z.im = 0
    · simp only [punctured,mem_setOf,ne_eq,Complex.ext_iff,Complex.zero_re,Complex.zero_im,hi,
        not_true_eq_false,and_true,false_or]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h with h|h
        · exact ⟨some (),h⟩
        exact ⟨none,h⟩
      · rintro ⟨_|_,hz⟩ <;> simp [rays] at hz <;> linarith
    · simp [punctured,ne_eq,Complex.ext_iff,hi]

abbrev Moduli := FundamentalGroup plane two.upper
abbrev Frame := FundamentalGroup punctured one.upper
def inertia (b : Bool) : Moduli := two.generator id b
def rotation : Frame := one.generator (fun _ => false) ()

def free : Moduli ≃* FreeGroup Bool := two.free id

theorem peripheral (b : Bool) : free (inertia b) = FreeGroup.of b :=
  two.free_generator id b

theorem generated : Subgroup.closure (Set.range inertia) = ⊤ := two.generator_top id

theorem wind_generated : Subgroup.closure ({rotation} : Set Frame) = ⊤ := by
  rw [show ({rotation} : Set Frame) = Set.range (one.generator (fun _ => false)) by
    ext x; simp [rotation,eq_comm]; exact ⟨fun h => ⟨(),h⟩, fun ⟨(),h⟩ => h⟩]
  exact one.generator_top _

def degree : Frame ≃* Multiplicative ℤ where
  toFun := one.assign (fun _ => false) (fun _ => Multiplicative.ofAdd (1 : ℤ))
  invFun := zpowersHom Frame rotation
  map_mul' := map_mul _
  left_inv x := by
    have eq : (zpowersHom Frame rotation).comp
        (one.assign (fun _ => false) (fun _ => Multiplicative.ofAdd (1 : ℤ))) = MonoidHom.id _ := by
      apply MonoidHom.eq_of_eqOn_dense wind_generated
      intro t ht
      obtain rfl := mem_singleton_iff.mp ht
      rw [MonoidHom.comp_apply,rotation,one.assigns,zpowersHom_apply,MonoidHom.id_apply]
      exact zpow_one _
    exact DFunLike.congr_fun eq x
  right_inv w := by
    rw [zpowersHom_apply,map_zpow,rotation,one.assigns]
    rw [← ofAdd_zsmul,zsmul_eq_mul,mul_one]
    rfl

theorem degree_rotation : degree rotation = Multiplicative.ofAdd 1 :=
  one.assigns (fun _ => false) (fun _ => Multiplicative.ofAdd (1 : ℤ)) ()

end Punctures
end LeanK6.PeriodMaps.Atlas
