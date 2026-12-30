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

public import LeanK6.Rigidity.Cohomology.Atlas.Slits
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Explicit free presentation. Independent signs orient the chosen
peripheral loops, supporting in particular the positive meridians at
both endpoints of the four-point associativity interval. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {S : Set ℂ} {G J : Type*} [Group G]


namespace Slits

variable (D : Slits S J)

def charts [Nonempty J] (a : J → G) : Charts S G J where
  U := D.U
  op := D.op
  cov := D.cov
  g i z := if z.val.im < 0 then (a i)⁻¹ else 1
  trans := by
    intro i j z hi hj
    by_cases ij : i = j
    · subst j
      simp
    have hc : Continuous (fun z : S => z.val.im) :=
      Complex.continuous_im.comp continuous_subtype_val
    rcases lt_or_gt_of_ne (D.hit i j ij z hi hj) with h|h
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y hy
      simp [show y.val.im < 0 from hy,h]
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y hy
      simp [not_lt.mpr (le_of_lt (show (0 : ℝ) < y.val.im from hy)),not_lt.mpr h.le]

theorem value [Nonempty J] (a : J → G) (i : J) :
    (D.charts a).T (D.channel i) = (a i)⁻¹ := by
  rw [(D.charts a).in_chart _ i (range_subset_iff.mp (D.channel_image i))]
  simp [Charts.val,charts,upper,lower]

theorem eval_ring [Nonempty J] (a : J → G) (e i : J) (he : a e = 1) :
    (D.charts a).holonomy _ (D.ring e i) = a i := by
  rw [ring,Charts.holonomy_loop,Charts.read_trans,Charts.read_symm,D.value,D.value,he]
  group

theorem ring_self (e : J) : D.ring e e = 1 := by
  rw [ring,← PathClasses.hom (Path.Homotopy.reflTransSymm _),PathClasses.refl]

section
variable (A : Slits S (Option J)) (neg : J → Bool)

def generator (i : J) : FundamentalGroup S A.upper :=
  if neg i then (A.ring none (some i))⁻¹ else A.ring none (some i)

def assign (f : J → G) : FundamentalGroup S A.upper →* G :=
  (A.charts (fun u => u.elim 1 (fun i => if neg i then (f i)⁻¹ else f i))).holonomy _

theorem assigns (f : J → G) (i : J) :
    A.assign neg f (A.generator neg i) = f i := by
  have e := A.eval_ring (fun u => u.elim 1 (fun i => if neg i then (f i)⁻¹ else f i))
    none (some i) rfl
  change A.assign neg f (A.ring none (some i)) = (if neg i then (f i)⁻¹ else f i) at e
  cases h : neg i <;> simp [generator,h,e]

theorem generator_top :
    Subgroup.closure (Set.range (A.generator neg)) = ⊤ := by
  let H := Subgroup.closure (Set.range (A.generator neg))
  refine eq_top_iff.mpr ?_
  rw [← A.generate none,Subgroup.closure_le]
  rintro _ ⟨_|i,rfl⟩
  · rw [A.ring_self]
    exact H.one_mem
  have h : A.generator neg i ∈ H := Subgroup.subset_closure (Set.mem_range_self i)
  cases hi : neg i <;> simpa [generator,hi] using h

def free : FundamentalGroup S A.upper ≃* FreeGroup J where
  toFun := A.assign neg FreeGroup.of
  invFun := FreeGroup.lift (A.generator neg)
  map_mul' := map_mul _
  left_inv x := by
    have h : (FreeGroup.lift (A.generator neg)).comp (A.assign neg FreeGroup.of) =
        MonoidHom.id _ := by
      apply MonoidHom.eq_of_eqOn_dense (A.generator_top neg)
      rintro _ ⟨i,rfl⟩
      rw [MonoidHom.comp_apply,A.assigns,FreeGroup.lift_apply_of,MonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  right_inv w := by
    have h : (A.assign neg FreeGroup.of).comp (FreeGroup.lift (A.generator neg)) =
        MonoidHom.id _ := by
      apply FreeGroup.ext_hom
      intro i
      rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,A.assigns,MonoidHom.id_apply]
    exact DFunLike.congr_fun h w

theorem free_generator (i : J) : A.free neg (A.generator neg i) = FreeGroup.of i :=
  A.assigns neg FreeGroup.of i

end
end Slits
end LeanK6.PeriodMaps.Atlas
