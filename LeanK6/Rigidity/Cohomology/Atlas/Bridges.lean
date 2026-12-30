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

public import LeanK6.Rigidity.Cohomology.Atlas.PathCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A covering with two anchors gives one based generator for each chart other than the
reference chart.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X G J : Type*} [TopologicalSpace X] [Group G]

namespace PathClasses
variable {o d x y z : X}

theorem cancel (a b : Path o x) (p : Path x y) :
    loop (a.trans b.symm) = loop ((a.trans p).trans (b.trans p).symm) := by
  rw [Path.trans_symm]
  apply hom
  exact ((Path.Homotopy.refl _).hcomp ((Path.Homotopy.reflTrans _).symm.trans
    (((Path.Homotopy.reflTransSymm p).hcomp (Path.Homotopy.refl _)).trans
      (Path.Homotopy.transAssoc _ _ _)))).trans (Path.Homotopy.transAssoc _ _ _).symm

theorem all_paths (U : J → Set X) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (accessible : ∀ i x, x ∈ U i → JoinedIn (U i) o x)
    (H : Subgroup (FundamentalGroup X o))
    (bridge : ∀ i j {x : X} (a b : Path o x),
      Set.range a ⊆ U i → Set.range b ⊆ U j → loop (a.trans b.symm) ∈ H) :
    H = ⊤ := by
  let P : ∀ {x y : X}, Path x y → Prop :=
    fun {x y} p => ∀ i j (a : Path o x) (b : Path o y),
      Set.range a ⊆ U i → Set.range b ⊆ U j → loop ((a.trans p).trans b.symm) ∈ H
  have short {x y : X} (p : Path x y) (k : J) (hp : Set.range p ⊆ U k) : P p := by
    intro i j a b ha hb
    obtain ⟨u,hu⟩ := accessible k x (hp p.source_mem_range)
    have hu' := Set.range_subset_iff.mpr hu
    have h₁ := bridge i k a u ha hu'
    have h₂ := bridge k j (u.trans p) b (by rw [Path.trans_range]; exact union_subset hu' hp) hb
    have e := window_join a (Path.refl _) u p b
    rw [hom (((Path.Homotopy.refl _).hcomp (Path.Homotopy.reflTrans p)).hcomp
      (Path.Homotopy.refl _)),hom ((Path.Homotopy.transRefl a).hcomp
        (Path.Homotopy.refl _))] at e
    rw [e]
    exact H.mul_mem h₂ h₁
  have join {x y z : X} (p : Path x y) (q : Path y z) (hp : P p) (hq : P q) :
      P (p.trans q) := by
    intro i j a b ha hb
    obtain ⟨k,hk⟩ := cov y
    obtain ⟨u,hu⟩ := accessible k y hk
    rw [window_join a p u q b]
    exact H.mul_mem (hq k j u b (range_subset_iff.mpr hu) hb)
      (hp i k a u ha (range_subset_iff.mpr hu))
  have congr {x y : X} (p q : Path x y) (e : p.Homotopic q) (hp : P p) : P q := by
    obtain ⟨h⟩ := e
    intro i j a b ha hb
    rw [← hom (((Path.Homotopy.refl a).hcomp h).hcomp (Path.Homotopy.refl b.symm))]
    exact hp i j a b ha hb
  rw [eq_top_iff]
  intro g _
  obtain ⟨p,rfl⟩ := onto g
  obtain ⟨i,hi⟩ := cov o
  have h := path_induction U op cov P short join congr p i i (Path.refl _) (Path.refl _)
    (by rintro _ ⟨_,rfl⟩; exact hi) (by rintro _ ⟨_,rfl⟩; exact hi)
  simpa only [trans,refl,symm,inv_one,mul_one,one_mul] using h

theorem two_anchors (U : J → Set X) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (accessible : ∀ i x, x ∈ U i → JoinedIn (U i) o x)
    (simple : ∀ i {x : X} (a b : Path o x),
      Set.range a ⊆ U i → Set.range b ⊆ U i → a.Homotopic b)
    (overlap : ∀ i j, i ≠ j → ∀ x, x ∈ U i → x ∈ U j →
      JoinedIn (U i ∩ U j) x o ∨ JoinedIn (U i ∩ U j) x d)
    (v : J → Path o d) (hv : ∀ i, Set.range (v i) ⊆ U i)
    (e : J) (H : Subgroup (FundamentalGroup X o))
    (basis : ∀ i, loop ((v i).trans (v e).symm) ∈ H) : H = ⊤ := by
  apply all_paths U op cov accessible
  intro i j x a b ha hb
  have same {y : X} (l r : Path o y) (hl : Set.range l ⊆ U i) (hr : Set.range r ⊆ U j)
      (u : Path x y) (hu : ∀ t, u t ∈ U i ∩ U j) :
      loop (a.trans b.symm) = loop (l.trans r.symm) := by
    obtain ⟨h₁⟩ := simple i (a.trans u) l (by
      rw [Path.trans_range]; exact union_subset ha (range_subset_iff.mpr fun t => (hu t).1)) hl
    obtain ⟨h₂⟩ := simple j (b.trans u) r (by
      rw [Path.trans_range]; exact union_subset hb (range_subset_iff.mpr fun t => (hu t).2)) hr
    exact (cancel a b u).trans (hom (h₁.hcomp h₂.symm₂))
  by_cases h : i = j
  · subst j
    obtain ⟨q⟩ := simple i a b ha hb
    rw [hom (q.hcomp (Path.Homotopy.refl _)),← hom (Path.Homotopy.reflTransSymm b),refl]
    exact H.one_mem
  rcases overlap i j h _ (ha a.target_mem_range) (hb b.target_mem_range) with ⟨u,hu⟩|⟨u,hu⟩
  · rw [same (Path.refl _) (Path.refl _) (by rintro _ ⟨_,rfl⟩; exact ha a.source_mem_range)
      (by rintro _ ⟨_,rfl⟩; exact hb b.source_mem_range) u hu,trans,symm,refl,inv_one,one_mul]
    exact H.one_mem
  · rw [same (v i) (v j) (hv i) (hv j) u hu]
    have he := window_join (v i) (Path.refl _) (v e) (Path.refl _) (v j)
    rw [hom (((Path.Homotopy.refl _).hcomp (Path.Homotopy.reflTrans _)).hcomp
      (Path.Homotopy.refl _)),hom ((Path.Homotopy.transRefl (v i)).hcomp
        (Path.Homotopy.refl _)),hom ((Path.Homotopy.transRefl (v e)).hcomp
          (Path.Homotopy.refl _))] at he
    rw [he,hom ((Path.Homotopy.transRefl (v i)).hcomp
        (Path.Homotopy.refl (v e).symm))]
    apply H.mul_mem _ (basis i)
    simpa only [← symm, Path.trans_symm, Path.symm_symm] using H.inv_mem (basis j)

end PathClasses
end LeanK6.PeriodMaps.Atlas
