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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowTests

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

open Components Data.Field
variable {K : Type} [Field K] (q : Data m K) (hm : 2 ≤ m) (u : Data.Moving q)

include hm

theorem at_marking (l : Option (Fin m))
    (e : point u = point (Data.Moving.marked q l)) :
    ∃ a : Slot (Data.Field.reconstruct q), IsUnit (test hm u a) := by
  let T := Data.Field.reconstruct q
  have h := frame_at (adapted q) hm l
  cases l with
  | some k =>
    refine ⟨.input k,(input_iff u (i:=k) h).mpr ⟨0,?_,by simp [InputOpen]⟩⟩
    rw [add_zero]
    apply (eval_finite u (T.marking hm (some k)).ne _).mp
    rw [e]
    have p : Input q k (T.marking hm (some k)) := h
    exact (eval_finite (Data.Moving.marked q (some k)) (T.marking hm (some k)).ne _).mpr p.finite
  | none =>
    refine ⟨.output,(output_iff u h).mpr ⟨0,?_,by simp [OutputOpen]⟩⟩
    apply (eval_reciprocal u (T.marking hm none).ne _).mp
    rw [e]
    exact (eval_reciprocal (Data.Moving.marked q none) (T.marking hm none).ne _).mpr (by rw [ReciprocalAt,Data.Moving.marked,zero_mul])

theorem at_junction (N : Edge q)
    (e : point u = junction q (RingHom.id K) N) :
    ∃ a : Slot (Data.Field.reconstruct q), IsUnit (test hm u a) := by
  refine ⟨.node N,(node_iff u (adapted q) N).mpr ⟨0,0,?_,?_,by simp [Around]⟩⟩
  · apply (eval_finite u (seam q N).ik _).mp
    rw [e]
    exact lower_high q (RingHom.id K) N _
  · apply (eval_reciprocal u (seam q N).ij _).mp
    rw [e]
    exact at_component q (RingHom.id K) N.val _

theorem at_special (V : Vtx q) (z : PLine K)
    (e : point u = component q (RingHom.id K) V z)
    (g : Special q (RingHom.id K) V z) :
    ∃ a : Slot (Data.Field.reconstruct q), IsUnit (test hm u a) := by
  rcases g with ⟨l,r⟩|⟨N,r⟩
  · exact at_marking q hm u l (e.trans r.symm)
  · exact at_junction q hm u N (e.trans r.symm)

omit hm

theorem regular_evaluation (V : Vtx q) (x : K)
    (g : ¬ Special q (RingHom.id K) V (PLine.affine x))
    (e : i ≠ j) (hi : i ∈ V.val) (l : V.val ⊆ domain q i j) (hm : 2 ≤ m) :
    eval e (component q (RingHom.id K) V (PLine.affine x)) ≠ PLine.affine 1 := by
  intro h
  by_cases r : V.val = domain q i j
  · have hj : j ∈ V.val := r.symm ▸ (screen_one q e).1
    have p := eval_at_label q (RingHom.id K) V e l hj
    rw [(screen_one q e).2,RingHom.id_apply] at p
    have a := h.trans p.symm
    rw [eval_at_affine q _ V e l,eval_at_affine q _ V e l] at a
    have b : x = axisValue q V j :=
      mul_left_cancel₀ (sub_ne_zero.mpr (Components.separated q V e r).symm)
        (add_left_cancel (PLine.affine_injective a))
    rw [b] at g
    exact g (special_label q (RingHom.id K) hm V hj)
  · have t := ssubset_of_subset_of_ne l r
    rw [eval_strict q _ V _ e t,← Components.collapse q V e t hi,(screen_zero q _ _).2,RingHom.id_apply] at h
    exact zero_ne_one (PLine.affine_injective h)

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
