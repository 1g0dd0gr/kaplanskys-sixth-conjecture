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

public import LeanK6.LinkInvariants.Strands.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

variable [Finite V] [TopologicalSpace I] {X : I → V → E3}

theorem rising_track (u : ∀ i, Continuous fun y => X y i) {y : I}
    (b : Clear (X y) (X y ∘ σ)) (c : Loop σ) (t : ℝ) :
    Rising (𝓝 y) (fun z => track σ (X z) c) t := by
  let k := ⌊steps c * t⌋
  let j := (σ^k) c.out
  let a (s : ℝ) := steps c * s - k
  have v : StrictMono a := fun _ _ p => sub_lt_sub_right (mul_lt_mul_of_pos_left p (steps_pos c)) _
  have d : Continuous a := by unfold a;fun_prop
  have e : ∀ᶠ s in 𝓝 t, a s ∈ Ioo (-1:ℝ) 1 :=
    (d.tendsto t).eventually (isOpen_Ioo.eventually_mem (step_mem _))
  obtain ⟨l,r,m,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  obtain ⟨P,p,q⟩ := b.probe j
  have w (i : V) := (P.continuous.comp (u i)).tendsto y
  refine ⟨P,l,r,m,?_⟩
  filter_upwards [(w _).eventually_lt (w _) p,(w _).eventually_lt (w _) q] with z h a'
  intro s hs t ht b
  simp only [comp_apply,track]
  rw [follow_formula _ _ _ k (g hs),follow_formula _ _ _ k (g ht)]
  exact elbow_increasing h a' (v b)

theorem travel (u : ∀ i, Continuous fun y => X y i) (b : ∀ y, Clear (X y) (X y ∘ σ)) :
    RegularFamily (fun y => track σ (X y)) :=
  ⟨continuous_track u σ,fun _ => track_periodic _ _,fun y => track_embedded (b y),
    fun y => rising_track u (b y)⟩

variable {x : V → E3}

theorem track_core (h : Clear x (x ∘ σ)) : Core (track σ x) :=
  travel (X:=fun _ : Unit => x) (fun _ => continuous_const) (fun _ => h)

def step (c : Loop σ) (t : ℝ) := (σ^⌊steps c*t⌋) c.out

omit [Finite V] in
theorem loop_step (c : Loop σ) (t : ℝ) : loop σ (step c t) = c := by simp [step]

theorem right_segment (x : V → E3) (c : Loop σ) (t : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), track σ x c (t+r) = track σ x c t +
      (r*(steps c:ℝ)) • (x (σ (step c t)) - x (step c t)) := by
  let k := ⌊steps c*t⌋
  have d : Continuous (fun r : ℝ => steps c*(t+r)) := by fun_prop
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), steps c*(t+r) < k+1 := by
    exact ((d.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (show (steps c:ℝ)*(t+0) < k+1 by
        simp [k]))
  filter_upwards [e,self_mem_nhdsWithin] with r u v
  have l : (k:ℝ) ≤ steps c*(t+r) :=
    (Int.floor_le _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (le_of_lt v)) (steps_pos c).le)
  have i := Int.floor_eq_iff.mpr ⟨l,u⟩
  unfold track follow step
  rw [i,show Int.fract (steps c*(t+r)) = Int.fract (steps c*t) + r*(steps c:ℝ) by
    rw [Int.fract,Int.fract,i];unfold k;ring,blend_step]

theorem starts_iff (x : V → E3) (c : Loop σ) (t : ℝ) (w : E3) :
    Starts (track σ x c) t w ↔ ∃ q : ℝ, 0 < q ∧ q • w = x (σ (step c t)) - x (step c t) := by
  constructor
  · rintro ⟨q,p,g⟩
    obtain ⟨r,a,b,e⟩ := (g.and ((right_segment x c t).and self_mem_nhdsWithin)).exists
    have h := add_left_cancel (a.symm.trans b)
    rw [mul_smul,mul_smul] at h
    have k := smul_right_injective _ (ne_of_gt e) h
    refine ⟨q / steps c, div_pos p (steps_pos c), ?_⟩
    rw [div_eq_inv_mul,mul_smul,k,inv_smul_smul₀ (steps_pos c).ne']
  rintro ⟨q,p,h⟩
  refine ⟨steps c*q,mul_pos (steps_pos c) p,?_⟩
  filter_upwards [right_segment x c t] with r g
  rw [g,← h,← mul_smul,mul_assoc]

theorem track_straight (σ : Equiv.Perm V) (x : V → E3) : StraightOut (track σ x) :=
  fun c t => ⟨_,(starts_iff x c t _).mpr ⟨1,one_pos,one_smul _ _⟩⟩

end LeanK6.Divisibility.Strands
end

