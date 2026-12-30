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

public import LeanK6.Moduli.Relabeling.TreeCoarse
public import LeanK6.Moduli.Relabeling.WeightLaw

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


variable (σ : Equiv.Perm (Fin m))

namespace Weight

def backAxis (V : T.Node) : Axis V where
  i := σ.symm (axis (node σ V)).i
  j := σ.symm (axis (node σ V)).j
  k := σ.symm (axis (node σ V)).k
  below := fork_back σ (axis (node σ V)).below
  above := by
    have h := (axis (node σ V)).above
    rw [parent_eq] at h
    exact fork_back σ h

theorem back_low (V : T.Node) :
    dist σ.symm (axis (node σ V)).low = (backAxis σ V).low := rfl

theorem back_high (V : T.Node) :
    dist σ.symm (axis (node σ V)).high = (backAxis σ V).high := rfl

theorem congr_axis {V : T.Node} {W : U.Node} (e : T = U) (d : V.val.val = W.val.val) :
    (axis V).low = (axis W).low ∧ (axis V).high = (axis W).high := by
  subst U
  have k : V = W := Subtype.ext (Subtype.ext d)
  rw [k]
  exact ⟨rfl,rfl⟩

theorem back_twice (V : T.Node) :
    dist σ.symm (backAxis σ.symm (node σ V)).low = (axis V).low ∧
    dist σ.symm (backAxis σ.symm (node σ V)).high = (axis V).high := by
  rw [← back_low,← back_high,Equiv.symm_symm,dist_symm,dist_symm]
  exact congr_axis (tree_symm σ T) (cluster_symm σ V.val.val)

variable [Algebra ℂ R]

theorem seam_back (q : Coarse T R) (V : T.Node) :
    seam (coordinates (coarse σ q)) (backAxis σ.symm (node σ V)) (axis (node σ V)) =
    seam (coordinates q) (axis V) (backAxis σ V) := by
  rw [seam,seam,coarse_slope,coarse_slope,(back_twice σ V).1,(back_twice σ V).2,
    back_low,back_high]

theorem tangent_coarse (q : Coarse T R) (i : Option (Fin m)) (A B : Distance m) :
    tangent (coordinates (coarse σ q)) (mark σ i) A B =
      tangent (coordinates q) i (dist σ.symm A) (dist σ.symm B) := by
  cases i
  · exact coarse_slope σ q B A
  exact coarse_slope σ q A B

variable [Fact (2 ≤ m)]

def backMark (T : Tree m) (i : Option (Fin m)) : Distance m :=
  dist σ.symm ((tree σ T).marking Fact.out (mark σ i))

theorem back_at {x : Curves m} (h : x ∈ T.locus) (i : Option (Fin m)) :
    (backMark σ T i).At x i :=
  Distance.at_mark Fact.out h i (marking_back σ T Fact.out i)

theorem tangent_back (q : Coarse T R) (i : Option (Fin m)) :
    tangent (coordinates (coarse σ q)) (mark σ i)
        (backMark σ.symm (tree σ T) (mark σ i)) ((tree σ T).marking Fact.out (mark σ i)) =
      tangent (coordinates q) i (T.marking Fact.out i) (backMark σ T i) := by
  rw [tangent_coarse,backMark,Equiv.symm_symm,dist_symm,tree_symm,mark_symm]
  rfl

def scalar (q : Coarse T R) (k : Index m) : R :=
  k.elim (fun i => tangent (coordinates q) i (backMark σ T i) (T.marking Fact.out i))
    fun D => if h : D.val ∈ T.vertices then
      seam (coordinates q) (backAxis σ (D.strand h)) (axis (D.strand h)) else 1

theorem scalar_mark (q : Coarse T R) (i : Option (Fin m)) :
    scalar σ q (.inl i) = tangent (coordinates q) i (backMark σ T i) (T.marking Fact.out i) := rfl

theorem scalar_node (q : Coarse T R) (V : T.Node) :
    scalar σ q (.inr (Tree.cut V)) = seam (coordinates q) (backAxis σ V) (axis V) := by
  simp only [scalar,Sum.elim_inr,Tree.cut,dite_eq_left V.val.property]
  rfl

theorem scalar_outside (q : Coarse T R) (D : Cut m) (h : D.val ∉ T.vertices) :
    scalar σ q (.inr D) = 1 := by
  simp only [scalar,Sum.elim_inr,dite_eq_right h]

theorem scalar_inverse (q : Coarse T R) (k : Index m) :
    scalar σ q k * scalar σ.symm (coarse σ q) (idx σ k) = 1 := by
  have o : (1 : Test T).Open q := isUnit_one
  rcases k with i|D
  · rw [idx_inl,scalar_mark,scalar_mark,tangent_back,
      tangent_trans q o (fun x _ => back_at σ x.curve_mem i)
        (fun x _ => Distance.marking_at Fact.out x.curve_mem i)
        (fun x _ => back_at σ x.curve_mem i),self_tangent]
  by_cases h : D.val ∈ T.vertices
  · let V := D.strand h
    change scalar σ q (.inr (Tree.cut V)) * scalar σ.symm (coarse σ q)
      (idx σ (.inr (Tree.cut V))) = 1
    rw [idx_inr,cut_node,scalar_node,scalar_node,seam_back,
      seam_trans q o (inChart_self _) (inChart_self _) (inChart_self _)
        (backAxis σ V) (axis V) (backAxis σ V) rfl rfl,self_seam]
  rw [idx_inr,scalar_outside σ q D h,
    scalar_outside _ _ _ (mt (cut_mem σ T D).mp h),one_mul]


theorem scalar_section (q : Coarse T R) (k : Index m) :
    scalar σ q k * (coarse σ q).sectionAt (idx σ k) = q.sectionAt k := by
  rcases k with i|D
  · exact mul_zero _
  by_cases h : D.val ∈ T.vertices
  · let V := D.strand h
    change scalar σ q (.inr (Tree.cut V)) * (coarse σ q).sectionAt
      (idx σ (.inr (Tree.cut V))) = q.sectionAt (.inr (Tree.cut V))
    rw [idx_inr,cut_node,scalar_node,Coarse.section_node,Coarse.section_node,
      ← normal,coarse_slope,back_low,back_high,← normal]
    exact seam_section q (t := 1) isUnit_one (inChart_self _) (inChart_self _) _ _ rfl
  rw [idx_inr,scalar_outside σ q D h,Coarse.section_outside _ _ (mt (cut_mem σ T D).mp h),
    Coarse.section_outside q D h,one_mul]

theorem scalar_push [Algebra ℂ S] (q : Coarse T R) (f : R →+* S) (k : Index m) :
    f (scalar σ q k) = scalar σ (q.push f) k := by
  have o : (1 : Test T).Open q := isUnit_one
  rcases k with i|D
  · rw [scalar_mark,scalar_mark]
    exact tangent_push q o f (fun x _ => back_at σ x.curve_mem i)
      (fun x _ => Distance.marking_at Fact.out x.curve_mem i)
  by_cases h : D.val ∈ T.vertices
  · let V := D.strand h
    change f (scalar σ q (.inr (Tree.cut V))) = scalar σ (q.push f) (.inr (Tree.cut V))
    rw [scalar_node,scalar_node]
    exact seam_push q o f (inChart_self _) (inChart_self _) _ _ rfl
  rw [scalar_outside _ _ _ h,scalar_outside _ _ _ h,map_one]

end Weight

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
