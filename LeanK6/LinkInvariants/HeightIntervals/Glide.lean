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

public import LeanK6.LinkInvariants.HeightIntervals.Lane

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

def exchange (σ : Equiv.Perm V) (v : V) (y : V → ℝ) (i : V) : ℝ :=
  y (Equiv.swap v (σ v) i)

@[simp] theorem exchange_start (σ : Equiv.Perm V) (v : V) (y : V → ℝ) :
    exchange σ v y v = y (σ v) := by simp [exchange]

@[simp] theorem exchange_end (σ : Equiv.Perm V) (v : V) (y : V → ℝ) :
    exchange σ v y (σ v) = y v := by simp [exchange]

theorem exchange_other (σ : Equiv.Perm V) (v : V) (y : V → ℝ) (a : i ≠ v) (b : i ≠ σ v) :
    exchange σ v y i = y i := by simp [exchange,Equiv.swap_apply_of_ne_of_ne a b]

@[simp] theorem exchange_twice (σ : Equiv.Perm V) (v : V) (y : V → ℝ) :
    exchange σ v (exchange σ v y) = y := by funext i; simp [exchange]

theorem injective_exchange (σ : Equiv.Perm V) (v : V) (s : Function.Injective y) :
    Function.Injective (exchange σ v y) :=
  s.comp (Equiv.swap v (σ v)).injective

def anchor (σ : Equiv.Perm V) (v i : V) := if i = v then σ.symm v else i

def glide (σ : Equiv.Perm V) (v : V) (x y : V → ℝ) (i : V) : ℝ :=
  edgeAt σ x y (anchor σ v i) (exchange σ v y i)

theorem anchor_ne (s : NoShort σ) (v i : V) : anchor σ v i ≠ v := by
  by_cases e : i = v
  · simpa [anchor,e] using s.pred v
  simp [anchor,e]

theorem glide_other (a : i ≠ v) (b : i ≠ σ v) :
    glide σ v x y i = x i := by
  rw [glide,exchange_other _ _ _ a b,anchor,ite_eq_right a,edgeAt_first]

theorem glide_start (a : i ≠ v) :
    glide σ v x y i = edgeAt σ x y i (exchange σ v y i) := by
  rw [glide,anchor,ite_eq_right a]

theorem glide_end (a : i ≠ v) (b : y i ≠ y (σ i)) :
    glide σ v x y (σ i) = edgeAt σ x y i (exchange σ v y (σ i)) := by
  by_cases e : σ i = v
  · rw [glide,anchor,ite_eq_left e,← e,σ.symm_apply_apply]
  rw [glide_other e (σ.injective.ne a),exchange_other _ _ _ e (σ.injective.ne a),edgeAt]
  exact (xAt_second x y _ _ b).symm

theorem glide_slope (a : i ≠ v) (b : y i ≠ y (σ i))
    (d : exchange σ v y i ≠ exchange σ v y (σ i)) :
    edgeSlope σ (glide σ v x y) (exchange σ v y) i = edgeSlope σ x y i := by
  unfold edgeSlope
  rw [LinkPosition.slope,glide_start a,glide_end a b,
    div_eq_iff (sub_ne_zero.mpr d.symm)]
  unfold edgeAt xAt
  ring

theorem glide_line (a : i ≠ v) (b : y i ≠ y (σ i))
    (d : exchange σ v y i ≠ exchange σ v y (σ i)) (x : V → ℝ) (t : ℝ) :
    edgeAt σ (glide σ v x y) (exchange σ v y) i t = edgeAt σ x y i t := by
  rw [edgeAt,xAt,glide_start a]
  have e := glide_slope (x:=x) a b d
  unfold edgeSlope at e
  rw [e]
  unfold edgeAt xAt
  ring

theorem glide_twice (s : NoShort σ) (b : Function.Injective y) (v : V) (x : V → ℝ) :
    glide σ v (glide σ v x y) (exchange σ v y) = x := by
  funext i
  rw [glide,exchange_twice,glide_line (anchor_ne s v i) (b.ne (s.step _))
    ((injective_exchange σ v b).ne (s.step _))]
  by_cases e : i = v
  · subst i
    have h := xAt_second x y _ _ (b.ne (s.step (σ.symm v)))
    simpa [edgeAt,anchor] using h
  simp [anchor,e]

theorem exchange_fixed (a : y v = y (σ v)) : exchange σ v y = y := by
  funext i
  by_cases e : i = v
  · rw [e,exchange_start,a]
  by_cases g : i = σ v
  · rw [g,exchange_end,a]
  exact exchange_other _ _ _ e g

theorem glide_fixed (s : NoShort σ) (h : SingleTie y v (σ v)) (x : V → ℝ) :
    glide σ v x y = x := by
  funext i
  rw [glide,exchange_fixed h.2.1]
  by_cases e : i = v
  · subst i
    have b := xAt_second x y _ _ (h.ne s (s.pred v))
    simpa [edgeAt,anchor] using b
  simp [anchor,e]


variable {I : Type*} {l : Filter I} {A B : I → V → ℝ}

theorem tends_exchange (σ : Equiv.Perm V) (v : V) (b : Tendsto B l (𝓝 y)) :
    Tendsto (fun w => exchange σ v (B w)) l (𝓝 (exchange σ v y)) :=
  tendsto_pi_nhds.mpr fun _i => tends_coord b _

theorem tends_glide (s : NoShort σ) (u : ∀ i, i ≠ v → y i ≠ y (σ i))
    (a : Tendsto A l (𝓝 x)) (b : Tendsto B l (𝓝 y)) :
    Tendsto (fun w => glide σ v (A w) (B w)) l (𝓝 (glide σ v x y)) :=
  tendsto_pi_nhds.mpr fun i => tends_xAt a b (u _ (anchor_ne s v i))
    (tends_coord (tends_exchange σ v b) i)

end LeanK6.Divisibility.Slabs
end

