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

public import LeanK6.Moduli.Relabeling.WeightBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Ratios
open Ratios.Data (coordinates)

variable {m : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]


variable [Algebra ℂ R] [Algebra ℂ S] [Fact (2 ≤ m)] (σ : Equiv.Perm (Fin m))

def weight (q : Coarse T R) (k : Index m) : Rˣ :=
  ⟨Weight.scalar σ q k,Weight.scalar σ.symm (coarse σ q) (idx σ k),
    Weight.scalar_inverse σ q k,by rw [mul_comm]; exact Weight.scalar_inverse σ q k⟩

theorem weight_section (q : Coarse T R) (k : Index m) :
    (weight σ q k : R) * (coarse σ q).sectionAt (idx σ k) = q.sectionAt k :=
  Weight.scalar_section σ q k

theorem weight_symm (q : Coarse T R) (k : Index m) :
    weight σ q k * weight σ.symm (coarse σ q) (idx σ k) = 1 :=
  Units.ext (Weight.scalar_inverse σ q k)

theorem weight_push (q : Coarse T R) (f : R →+* S) (k : Index m) :
    Units.map f.toMonoidHom (weight σ q k) = weight σ (q.push f) k :=
  Units.ext (Weight.scalar_push σ q f k)

variable {q : Coarse T R} {p : Coarse U R}

namespace Weight

omit [Algebra ℂ R] [Fact (2 ≤ m)] in
theorem tangent_rel {d e : Data m R} (h : d.Rel e)
    (i : Option (Fin m)) (A B : Distance m) : tangent d i A B = tangent e i A B := by
  cases i
  · exact h.slope B A
  exact h.slope A B

omit [Algebra ℂ R] [Fact (2 ≤ m)] in
theorem seam_rel {d e : Data m R} (h : d.Rel e) {V : T.Node} {W : U.Node}
    (A : Axis V) (B : Axis W) : seam d A B = seam e A B := by
  rw [seam,seam,h.slope,h.slope]

theorem common_mark (h : q.Common p) (i : Option (Fin m)) :
    (h.weight Fact.out (.inl i) : R) =
      tangent (coordinates q) i (U.marking Fact.out i) (T.marking Fact.out i) := by
  cases i with
  | none => exact Data.weight_output Fact.out h
  | some j => exact Data.weight_input Fact.out h j

theorem scalar_common_mark (h : q.Common p) (i : Option (Fin m)) :
    scalar σ q (.inl i) * ((common σ h).weight Fact.out (idx σ (.inl i)) : R) =
    (h.weight Fact.out (.inl i) : R) * scalar σ p (.inl i) := by
  have o : (overlap T U).Open q := h.meets
  have a (x : Coarse T ℂ) (_ : x.Meets U) := back_at σ x.curve_mem i
  have b (x : Coarse T ℂ) (_ : x.Meets U) := Distance.marking_at Fact.out x.curve_mem i
  have c (x : Coarse T ℂ) (u : x.Meets U) := back_at σ (overlap_complex.mp u) i
  have d (x : Coarse T ℂ) (u : x.Meets U) := Distance.marking_at Fact.out (overlap_complex.mp u) i
  rw [idx_inl,scalar_mark,scalar_mark,common_mark,common_mark,tangent_coarse,
    ← tangent_rel (Data.common_iff.mp h),mul_comm,mul_comm (tangent _ _ (U.marking _ _) _)]
  exact (tangent_trans q o c a b).trans (tangent_trans q o c d b).symm

theorem common_node (h : q.Common p) (D : Cut m)
    (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices) :
    (h.weight Fact.out (.inr D) : R) =
      seam (coordinates q) (axis (D.strand w)) (axis (D.strand v)) :=
  Data.weight_node Fact.out h D v w

theorem common_node_back (h : q.Common p) (D : Cut m)
    (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices) :
    ((common σ h).weight Fact.out (idx σ (.inr D)) : R) =
      seam (coordinates q) (backAxis σ (D.strand w)) (backAxis σ (D.strand v)) := by
  rw [idx_inr,common_node (common σ h) (cut σ D)
    ((cut_mem σ T D).mpr v) ((cut_mem σ U D).mpr w),strand_eq,strand_eq,
    seam,seam,coarse_slope,coarse_slope,back_low,back_low,back_high,back_high]

theorem scalar_common_node (h : q.Common p) (D : Cut m)
    (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices) :
    scalar σ q (.inr D) * ((common σ h).weight Fact.out (idx σ (.inr D)) : R) =
    (h.weight Fact.out (.inr D) : R) * scalar σ p (.inr D) := by
  have o : (overlap T U).Open q := h.meets
  have a := inChart_self (overlap T U)
  have b := inChart_overlap T U
  rw [common_node h D v w,common_node_back σ h D v w,
    show scalar σ q (.inr D) = _ from scalar_node σ q (D.strand v),
    show scalar σ p (.inr D) = _ from scalar_node σ p (D.strand w),
    ← seam_rel (Data.common_iff.mp h),mul_comm,mul_comm (seam _ (axis _) _),
    seam_trans q o b a a (backAxis σ (D.strand w)) (backAxis σ (D.strand v))
      (axis (D.strand v)) rfl rfl,
    seam_trans q o b b a (backAxis σ (D.strand w)) (axis (D.strand w))
      (axis (D.strand v)) rfl rfl]

end Weight

theorem weight_common (h : q.Common p) (k : Index m) :
    weight σ q k * (common σ h).weight Fact.out (idx σ k) =
    h.weight Fact.out k * weight σ p k := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  rcases k with i|D
  · exact Weight.scalar_common_mark σ h i
  by_cases d : D.val ∈ T.vertices ∧ D.val ∈ U.vertices
  · exact Weight.scalar_common_node σ h D d.1 d.2
  have u : IsUnit ((coarse σ p).sectionAt (idx σ (.inr D))) := by
    by_cases w : D.val ∈ U.vertices
    · have v : D.val ∉ T.vertices := fun x => d ⟨x,w⟩
      exact IsUnit.of_mul_eq_one_right _ (((common σ h).weight_section Fact.out
        (idx σ (.inr D))).trans (Coarse.section_outside _ _ (mt (cut_mem σ T D).mp v)))
    rw [idx_inr,Coarse.section_outside _ _ (mt (cut_mem σ U D).mp w)]
    exact isUnit_one
  apply u.mul_left_inj.mp
  rw [mul_assoc,(common σ h).weight_section,weight_section,mul_assoc,
    weight_section,h.weight_section]

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
