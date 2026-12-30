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

public import LeanK6.Moduli.MarkedSpheres.Project

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] (x : Stable m r) {i j a b k : Fin m}

def screen (i j : Fin m) : Fin m → ℂ := fun k => value (project x i k j)

abbrev domain (i j : Fin m) := support (project x) i j

theorem screen_limit (h : k ∈ domain x i j) :
    Tendsto (fun u : Roots m r => normalize u.confVal i k j) (stalk x) (𝓝 (screen x i j k)) :=
  (value_continuousAt (mem_support.mp h)).tendsto.comp (project_tendsto x i k j)

theorem screen_set {z : ℂ} (h :
    Tendsto (fun u : Roots m r => normalize u.confVal i k j) (stalk x) (𝓝 z)) :
    k ∈ domain x i j ∧ screen x i j k = z := by
  have he : project x i k j = (z : OnePoint ℂ) :=
    tendsto_nhds_unique (project_tendsto x i k j) (OnePoint.continuous_coe.continuousAt.tendsto.comp h)
  rw [mem_support,screen,he,value_coe]
  exact ⟨OnePoint.coe_ne_infty _,rfl⟩

theorem screen_zero (i j : Fin m) : i ∈ domain x i j ∧ screen x i j i = 0 :=
  screen_set x (tendsto_const_nhds.congr fun _ => by simp [normalize])

theorem screen_one (h : i ≠ j) : j ∈ domain x i j ∧ screen x i j j = 1 := by
  apply screen_set
  refine tendsto_const_nhds.congr fun u => ?_
  rw [normalize,div_self (sub_ne_zero.mpr (u.confVal_injective.ne h.symm))]

theorem compose (h : i ≠ j) (g : a ≠ b) (ha : a ∈ domain x i j) (hb : b ∈ domain x i j)
    (hk : k ∈ domain x a b) :
    k ∈ domain x i j ∧ screen x i j k =
      screen x i j a + (screen x i j b - screen x i j a) * screen x a b k := by
  apply screen_set
  refine ((screen_limit x ha).add (((screen_limit x hb).sub (screen_limit x ha)).mul
    (screen_limit x hk))).congr fun u => ?_
  have h₁ := sub_ne_zero.mpr (u.confVal_injective.ne h.symm)
  have h₂ := sub_ne_zero.mpr (u.confVal_injective.ne g.symm)
  dsimp [normalize]
  field_simp
  ring

theorem rebase (h : i ≠ j) (ha : a ∈ domain x i j) (hb : b ∈ domain x i j)
    (d : screen x i j a ≠ screen x i j b) (hk : k ∈ domain x i j) :
    k ∈ domain x a b ∧ screen x a b k = normalize (screen x i j) a k b := by
  have g : a ≠ b := fun e => d (congrArg (screen x i j) e)
  apply screen_set
  refine (((screen_limit x hk).sub (screen_limit x ha)).div
    ((screen_limit x hb).sub (screen_limit x ha)) (sub_ne_zero.mpr d.symm)).congr fun u => ?_
  have h₁ := sub_ne_zero.mpr (u.confVal_injective.ne h.symm)
  have h₂ := sub_ne_zero.mpr (u.confVal_injective.ne g.symm)
  dsimp [normalize]
  rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,div_div_div_cancel_right₀ h₁]

theorem equal_domain (h : i ≠ j) (ha : a ∈ domain x i j) (hb : b ∈ domain x i j)
    (d : screen x i j a ≠ screen x i j b) : domain x a b = domain x i j := by
  have g : a ≠ b := fun e => d (congrArg (screen x i j) e)
  exact Subset.antisymm (fun _ hk => (compose x h g ha hb hk).1)
    (fun _ hk => (rebase x h ha hb d hk).1)

theorem separate (h : i ≠ j) (g : a ≠ b) (e : domain x a b = domain x i j) :
    screen x i j a ≠ screen x i j b := by
  have ha := (screen_zero x a b).1
  have hb := (screen_one x g).1
  rw [e] at ha hb
  have hi := (screen_zero x i j).1
  have hj := (screen_one x h).1
  rw [← e] at hi hj
  intro bad
  have u := (compose x h g ha hb hi).2
  have v := (compose x h g ha hb hj).2
  rw [bad,sub_self,zero_mul,add_zero,(screen_zero x i j).2] at u
  rw [bad,sub_self,zero_mul,add_zero,(screen_one x h).2] at v
  exact zero_ne_one (u.trans v.symm)

end LeanK6.Divisibility.Moduli
end
