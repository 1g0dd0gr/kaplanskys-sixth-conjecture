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

public import LeanK6.TensorNorms.WordNorms.Hull

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Integral and bounded coefficient streams -/
noncomputable section
namespace LeanK6.Ultra
open Filter LeanK6.GroundField LeanK6.TracePairing LeanK6.PartialTrace

variable {p : ℕ} [Fact p.Prime] {x y : ℕ → Local p} {a : Local p}

theorem Tracks.eventually_zero (h : ∀ᶠ k in atTop, x k = 0) : Tracks x 0 := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 h
  let f : ℕ → ℕ → Local p := fun k i => if k = i then x i else 0
  have one (i : ℕ) : Tracks (fun k => f k i) 0 := by
    let z : ℕ → PadicAlgCl p := fun k => if k = i then 1 else 0
    have hz : ∀ᶠ k in U, z k = 0 := by
      filter_upwards [(eventually_gt_atTop i).filter_mono Nat.hyperfilter_le_atTop] with k hk
      exact ite_eq_right hk.ne'
    let s : bounded (PadicAlgCl p) := ⟨z,0,hz.mono (by intro k hk; simp [hk])⟩
    have hs : reduce (PadicAlgCl p) s = 0 :=
      (reduce_eq_of_eventuallyEq (x:=s) (y:=0) hz).trans (map_zero _)
    have he : (fun k => x i * base (PadicAlgCl p) (s.val k)) = fun k => f k i := by
      funext k
      by_cases hk : k = i <;> simp [s,z,f,hk]
    simpa only [he,hs,mul_zero] using Tracks.raw (x i) s
  have eq : (fun k => ∑ i ∈ Finset.range r, f k i) = x := by
    funext k
    by_cases hk : k < r
    · simp [f,hk]
    · simp [f,hk,hr k (le_of_not_gt hk)]
  have t := Tracks.sum (Finset.range r) f (fun _ => 0) (fun i _ => one i)
  simpa only [eq, Finset.sum_const_zero] using t

theorem Tracks.congr (h : Tracks x a) (e : x =ᶠ[atTop] y) : Tracks y a := by
  have g : Tracks (fun k => y k-x k) 0 := Tracks.eventually_zero <|
    e.mono (fun k hk => sub_eq_zero.2 hk.symm)
  simpa only [sub_add_cancel,zero_add] using g.add h

def Shield (x : ℕ → Local p) : Prop := ∃ a, Tracks x a
def Clean (x : ℕ → Local p) : Prop := ∃ a, Tracks x a ∧ 0 ≤ ν p a

theorem Clean.shield (h : Clean x) : Shield x := h.imp (fun _ t => t.1)

theorem Clean.ge (h : Clean x) (e : Tracks x a) : 0 ≤ ν p a := by
  obtain ⟨b,hb,g⟩ := h
  rwa [e.unique hb]

theorem Clean.base_map {s : ℕ → PadicAlgCl p}
    (h : ∀ᶠ k in atTop, 0 ≤ localValue p (s k)) :
    Clean (fun k => base (PadicAlgCl p) (s k)) := by
  have m := h.filter_mono Nat.hyperfilter_le_atTop
  let w : bounded (PadicAlgCl p) := ⟨_, bounded_of_local p m⟩
  exact ⟨_, Tracks.ground w, le_ν_reduce p w 0 m⟩

namespace Shield
theorem const (a : Local p) : Shield (fun _ => a) := ⟨a,Tracks.const a⟩

theorem mul (h : Shield x) (g : Shield y) : Shield (fun k => x k * y k) :=
  ⟨_,h.choose_spec.mul g.choose_spec⟩

theorem add (h : Shield x) (g : Shield y) : Shield (fun k => x k + y k) :=
  ⟨_,h.choose_spec.add g.choose_spec⟩

theorem sum {I : Type*} [Fintype I] (f : ℕ → I → Local p)
    (h : ∀ i, Shield (fun k => f k i)) : Shield (fun k => ∑ i, f k i) :=
  ⟨_, Tracks.sum _ f (fun i => (h i).choose) (fun i _ => (h i).choose_spec)⟩

theorem congr (h : Shield x) (e : x =ᶠ[atTop] y) : Shield y :=
  ⟨_, h.choose_spec.congr e⟩
end Shield
end LeanK6.Ultra
