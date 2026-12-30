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

public import LeanK6.Moduli.UniversalCurve.Representability.Crossings
public import LeanK6.Moduli.MarkedSpheres.Markings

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


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

open Data.Moving

def sectionAt (k : Option (Fin m)) := point (marked (d.push f) k)

theorem eval_label (h : i ≠ j) (hk : k ∈ domain d i j) :
    eval h (sectionAt d f (some k)) = PLine.affine (f (screen d i j k)) :=
  (eval_finite _ h _).mpr ((Data.Field.finite d hk).push f)

theorem eval_out_label (h : i ≠ j) (hk : k ∉ domain d i j) :
    eval h (sectionAt d f (some k)) = PLine.infinity :=
  (eval_infinite _ h).mpr
    (show f (d.den i k j) = 0 by rw [outside d hk,map_zero])

theorem eval_no_label (h : i ≠ j) :
    eval h (sectionAt d f none) = PLine.infinity := (eval_infinite _ h).mpr rfl

theorem distinguished (hm : 2 ≤ m) :
    sectionAt d f none =
      component d f ((Data.Field.reconstruct d).top hm) PLine.infinity := by
  apply ext
  intro i j h
  rw [eval_no_label,all_infinite]

theorem finite_section (hm : 2 ≤ m) (k : Fin m) :
    let V := (Data.Field.reconstruct d).leaf hm k
    sectionAt d f (some k) = component d f V (PLine.affine (f (axisValue d V k))) := by
  let T := Data.Field.reconstruct d
  intro V
  apply ext
  intro i j h
  by_cases r : k ∈ domain d i j
  · have l : V.val ⊆ domain d i j := T.leaf_le hm (V:=⟨_,(fork_domain d h).vertex⟩) r
    rw [eval_label d f h r,eval_at_label d f V h l (T.mem_leaf hm k)]
  · have l : ¬ V.val ⊆ domain d i j := fun s => r (s (T.mem_leaf hm k))
    rw [eval_out_label d f h r,eval_outside d f V _ h l]

def labelPosition (hm : 2 ≤ m) : Option (Fin m) → PLine R
  | none => PLine.infinity
  | some k => PLine.affine (f (axisValue d ((Data.Field.reconstruct d).leaf hm k) k))

theorem on_platform (hm : 2 ≤ m) (k : Option (Fin m)) :
    sectionAt d f k =
      component d f ((Data.Field.reconstruct d).platform hm k) (labelPosition d f hm k) := by
  cases k
  · exact distinguished d f hm
  · exact finite_section d f hm _

theorem mark_ne_junction [Nontrivial R] (k : Option (Fin m)) (N : Edge d) :
    sectionAt d f k ≠ junction d f N := by
  intro e
  cases k with
  | none =>
    have r := congrArg (position d f (upper d N)) e
    rw [glue,at_component] at r
    exact PLine.affine_ne_infty _ (r.symm.trans (eval_no_label d f _))
  | some k =>
    by_cases h : k ∈ N.val.val
    · have r := congrArg (position d f N.val) e
      rw [junction,at_component] at r
      exact PLine.affine_ne_infty _ ((eval_label d f (anchors N.val).ne
        ((coordinate_domain d N.val).symm ▸ h)).symm.trans r)
    · have hi : first N.val ≠ k := fun a => h (a ▸ first_mem N.val)
      have F := fork_domain d hi
      have u : ¬ domain d (first N.val) k ⊆ N.val.val := fun s => h (s F.right)
      have l : N.val.val ⊂ domain d (first N.val) k :=
        ⟨((Data.Field.reconstruct d).nested N.val.property F.vertex
          (first_mem N.val) F.left).resolve_right u,u⟩
      have r := congrArg (eval hi) e
      rw [junction,eval_strict d f N.val _ hi l,eval_label d f hi F.right,
        (screen_zero d _ _).2,(screen_one d hi).2,map_zero,map_one] at r
      exact one_ne_zero (PLine.affine_injective r)

theorem unique_platform [Nontrivial R] (hm : 2 ≤ m) (k : Option (Fin m))
    {V : Vtx d} {z : PLine R} :
    sectionAt d f k = component d f V z ↔
      V = (Data.Field.reconstruct d).platform hm k ∧ z = labelPosition d f hm k := by
  constructor
  · intro e
    have q := e.symm.trans (on_platform d f hm k)
    by_cases h : V = (Data.Field.reconstruct d).platform hm k
    · subst V
      exact ⟨rfl,(component d f _).injective q⟩
    rcases (intersection d f h).mp q with ⟨N,a,b,c,l⟩|⟨N,b,a,l,c⟩
    · rw [a,c] at e
      exact (mark_ne_junction d f k N e).elim
    · rw [a,c] at e
      exact (mark_ne_junction d f k N (e.trans (glue d f N).symm)).elim
  · rintro ⟨h,rfl⟩
    rw [h]
    exact on_platform d f hm _

def Special (V : Vtx d) (z : PLine R) : Prop :=
  (∃ k : Option (Fin m), sectionAt d f k = component d f V z) ∨
  (∃ N : Edge d, junction d f N = component d f V z)

theorem special_above (hm : 2 ≤ m) (V : Vtx d) : Special d f V PLine.infinity := by
  by_cases h : V.val = univ
  · have e : V = (Data.Field.reconstruct d).top hm := Subtype.ext h
    rw [e]
    exact .inl ⟨none,distinguished d f hm⟩
  · exact .inr ⟨⟨V,h⟩,rfl⟩

theorem special_label (hm : 2 ≤ m) (V : Vtx d) (h : k ∈ V.val) :
    Special d f V (PLine.affine (f (axisValue d V k))) := by
  let T := Data.Field.reconstruct d
  have l := T.leaf_le hm (V:=V) h
  by_cases e : (T.leaf hm k).val = V.val
  · have eq : T.leaf hm k = V := Subtype.ext e
    rw [← eq]
    exact .inl ⟨some k,finite_section d f hm k⟩
  obtain ⟨N,u,w⟩ := bridge (C:=T) (U:=V) (T:=T.leaf hm k) (ssubset_of_subset_of_ne l e)
  have g : V = upper d N := u.symm
  rw [g,constant d N.val (upper d N) (ascend d N) (w (T.mem_leaf hm k)) (first_mem _)]
  exact .inr ⟨N,glue d f N⟩

theorem stable (hm : 2 ≤ m) (V : Vtx d) :
    Special d f V (PLine.affine 0) ∧ Special d f V (PLine.affine 1) ∧
      Special d f V PLine.infinity := by
  have x := special_label d f hm V (first_mem V)
  have y := special_label d f hm V (anchors V).right
  rw [zero,map_zero] at x
  rw [one,map_one] at y
  exact ⟨x,y,special_above d f hm V⟩

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
