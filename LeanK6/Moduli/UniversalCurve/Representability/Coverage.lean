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

public import LeanK6.Moduli.UniversalCurve.LineBundles.Line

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

theorem eval_finite {q : Data m R} (p : Data.Moving q) (h : i ≠ j) (u : R) :
    eval h (point p) = PLine.affine u ↔ p.AffineAt i j u :=
  PLine.eq.trans ((coordinate p h).agree_affine u)

theorem eval_infinite {q : Data m R} (p : Data.Moving q) (h : i ≠ j) :
    eval h (point p) = PLine.infinity ↔ p.den i j = 0 :=
  PLine.eq.trans ((coordinate p h).agree_infinity)

theorem finite_includes (p : Data.Moving d) (h : i ≠ j) (g : a ≠ b)
    (l : domain d a b ⊆ domain d i j) (s : p.den a b ≠ 0) :
    p.den i j ≠ 0 := by
  have hz : p.AffineAt a b (p.num a b / p.den a b) := (div_mul_cancel₀ _ s).symm
  exact ((p.affine h g (Data.Field.finite d (l (screen_zero d a b).1))
    (Data.Field.finite d (l (screen_one d g).1)) hz).unit h).ne_zero

theorem finite_nested (p : Data.Moving d) (h : i ≠ j) (g : a ≠ b)
    (r : p.den i j ≠ 0) (s : p.den a b ≠ 0) :
    domain d i j ⊆ domain d a b ∨ domain d a b ⊆ domain d i j := by
  have at_zero {u v : Fin m} (huv : u ≠ v) (e : p.den u v ≠ 0) :
      0 ∈ domain p.augment u.succ v.succ :=
    mem_filter.mpr ⟨mem_univ _,by rw [p.fresh_den huv]; exact isUnit_iff_ne_zero.mpr e⟩
  have old {u v w : Fin m} : w.succ ∈ domain p.augment u.succ v.succ ↔ w ∈ domain d u v := by
    simp only [Data.Field.domain,mem_filter,mem_univ,true_and]
    rfl
  rcases Data.Field.laminar p.augment (Fin.succ_injective m |>.ne h)
    (Fin.succ_injective m |>.ne g) (at_zero h r) (at_zero g s) with l|l
  · exact .inl (fun _ z => old.mp (l (old.mpr z)))
  · exact .inr (fun _ z => old.mp (l (old.mpr z)))

def FiniteAxis (p : Data.Moving d) (V : Vtx d) : Prop :=
  p.den (first V) (second V) ≠ 0

theorem finite_profile (p : Data.Moving d)
    (l : ∃ i j, i ≠ j ∧ p.den i j ≠ 0) :
    ∃ V : Vtx d, ∀ {i j : Fin m}, i ≠ j → (p.den i j ≠ 0 ↔ V.val ⊆ domain d i j) := by
  let F := univ.filter (FiniteAxis d p)
  have hf : F.Nonempty := by
    obtain ⟨i,j,h,r⟩ := l
    let V : Vtx d := ⟨domain d i j,(fork_domain d h).vertex⟩
    exact ⟨V,mem_filter.mpr ⟨mem_univ _,finite_includes d p (anchors V).ne h
      (coordinate_domain d V).symm.subset r⟩⟩
  obtain ⟨V,hV,minimal⟩ := exists_min_image F (fun W => W.val.card) hf
  have r : p.den (first V) (second V) ≠ 0 := (mem_filter.mp hV).2
  refine ⟨V,?_⟩
  intro i j h
  constructor
  · intro s
    have z := finite_nested d p (anchors V).ne h r s
    rw [coordinate_domain d V] at z
    rcases z with sub|sub
    · exact sub
    let W : Vtx d := ⟨domain d i j,(fork_domain d h).vertex⟩
    have hw : W ∈ F := mem_filter.mpr ⟨mem_univ _,finite_includes d p (anchors W).ne h
      (coordinate_domain d W).symm.subset s⟩
    exact (eq_of_subset_of_card_le sub (minimal W hw)).symm.subset
  · intro t
    exact finite_includes d p h (anchors V).ne
      ((coordinate_domain d V).subset.trans t) r

theorem all_infinite (hm : 2 ≤ m) (h : i ≠ j) :
    eval h (component d f ((Data.Field.reconstruct d).top hm) PLine.infinity) =
      PLine.infinity := by
  let V := (Data.Field.reconstruct d).top hm
  by_cases l : V.val ⊆ domain d i j
  · exact eval_at_infty d f V h (Subset.antisymm l (subset_univ _))
  · exact eval_outside d f V _ h l

theorem cover (hm : 2 ≤ m) (u : Data.Curve d) :
    ∃ (V : Vtx d) (z : PLine K), u = component d (RingHom.id K) V z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep u
  change ∃ (V : Vtx d) (z : PLine K), point p = component d (RingHom.id K) V z
  by_cases l : ∃ i j, i ≠ j ∧ p.den i j ≠ 0
  · obtain ⟨V,z⟩ := finite_profile d p l
    have hn := (z (anchors V).ne).mpr (coordinate_domain d V).symm.subset
    let x := p.num (first V) (second V) / p.den (first V) (second V)
    have hx : p.AffineAt (first V) (second V) x := (div_mul_cancel₀ _ hn).symm
    refine ⟨V,PLine.affine x,ext ?_⟩
    intro i j h
    by_cases e : V.val ⊆ domain d i j
    · rw [eval_at_affine d _ V h e]
      exact (eval_finite p h _).mpr (p.affine h (anchors V).ne
        (Data.Field.finite d (e (first_mem V))) (Data.Field.finite d (e (anchors V).right)) hx)
    · rw [eval_outside d _ V _ h e]
      exact (eval_infinite p h).mpr (Classical.byContradiction fun r => e ((z h).mp r))
  · refine ⟨(Data.Field.reconstruct d).top hm,PLine.infinity,ext ?_⟩
    intro i j h
    rw [all_infinite d _ hm h]
    exact (eval_infinite p h).mpr (Classical.byContradiction fun r => l ⟨i,j,h,r⟩)

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
