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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowSpecial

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

theorem gap_unit (V : Vtx q) (x : K)
    (e : point u = component q (RingHom.id K) V (PLine.affine x))
    (g : ¬ Special q (RingHom.id K) V (PLine.affine x))
    (ne : i ≠ j) (hi : i ∈ V.val) (l : V.val ⊆ domain q i j) :
    IsUnit (gap u i j) := by
  apply isUnit_iff_ne_zero.mpr
  intro r
  have b : eval ne (point u) = PLine.affine 1 :=
    (eval_finite u ne 1).mpr (by rw [AffineAt,one_mul];exact (sub_eq_zero.mp r).symm)
  rw [e] at b
  exact regular_evaluation q V x g ne hi l hm b

theorem smooth_regular (V : Vtx q) (x : K)
    (e : point u = component q (RingHom.id K) V (PLine.affine x))
    (g : ¬ Special q (RingHom.id K) V (PLine.affine x))
    (h : ((Data.Field.reconstruct q).leaf hm (first V)).val = V.val) :
    IsUnit (test (T:=Data.Field.reconstruct q) hm u (.input (first V))) := by
  let T := Data.Field.reconstruct q
  have v : T.leaf hm (first V) = V := Subtype.ext h
  change IsUnit (inputTest u (first V) (anchorPair (T.leaf hm (first V))))
  rw [v,inputTest,IsUnit.mul_iff,IsUnit.prod_iff]
  constructor
  · apply AffineAt.unit (u:=x) _ (anchors V).ne
    apply (eval_finite u (anchors V).ne x).mp
    rw [e]
    exact at_component q _ V _
  · intro j _
    have F := fork_domain q j.property
    have l : V.val ⊆ domain q (first V) j.val := by
      rw [← h]
      exact T.leaf_le hm (V:=⟨_,F.vertex⟩) F.left
    exact gap_unit q hm u V x e g j.property (first_mem V) l

theorem near_regular (N : Edge q) (x : K)
    (e : point u = component q (RingHom.id K) (upper q N) (PLine.affine x))
    (g : ¬ Special q (RingHom.id K) (upper q N) (PLine.affine x)) :
    IsUnit (test hm u (.node N)) := by
  let C := seam q N
  apply (node_iff u (adapted q) N).mpr
  have l := (high_domain q N).symm.subset
  have hx := eval_at_affine q (RingHom.id K) (upper q N) C.ik l x
  have a := (eval_finite u C.ik _).mp ((congrArg (eval C.ik) e).trans hx)
  have b : u.ReciprocalAt C.i C.j 0 := by
    apply (eval_reciprocal u C.ij _).mp
    rw [e]
    exact upper_low q (RingHom.id K) N _
  refine ⟨_,0,a,b,?_,by simp⟩
  intro j off
  have ne := C.outside off
  apply (gap_iff (C.high_to_outer a off) ne).mp
  have F := fork_domain q ne
  have hn : ¬ domain q C.i j ⊆ N.val.val := fun z => off (z F.right)
  have t : N.val.val ⊂ domain q C.i j :=
    ⟨((Data.Field.reconstruct q).nested N.val.property F.vertex C.first F.left).resolve_right hn,hn⟩
  exact gap_unit q hm u _ x e g ne ((ascend q N).1 C.first) (parent_le_of_lt q N ne t)

theorem field_slot : ∃ a : Slot (Data.Field.reconstruct q), IsUnit (test hm u a) := by
  let T := Data.Field.reconstruct q
  obtain ⟨p,ep⟩ := (realize q hm).surjective (point u)
  obtain ⟨⟨V,z⟩,rfl⟩ := Quot.exists_rep p
  have e : point u = component q (RingHom.id K) V z := ep.symm
  by_cases g : Special q (RingHom.id K) V z
  · exact at_special q hm u V z e g
  rcases PLine.cases z with ⟨x,rfl⟩|rfl
  · have l := T.leaf_le hm (V:=V) (first_mem V)
    by_cases s : (T.leaf hm (first V)).val = V.val
    · exact ⟨_,smooth_regular q hm u V x e g s⟩
    obtain ⟨N,r,_⟩ := bridge (C:=T) (T:=T.leaf hm (first V)) (U:=V)
      (ssubset_of_subset_of_ne l s)
    have r' : V = upper q N := r.symm
    rw [r'] at e g
    exact ⟨_,near_regular q hm u N x e g⟩
  · exact (g (special_above q _ hm V)).elim

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
