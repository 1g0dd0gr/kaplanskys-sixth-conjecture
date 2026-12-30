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

public import LeanK6.Rigidity.Cohomology.Atlas.Bridges
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Slit charts on the complement of real punctures. Each chart consists
of the two open half planes and one real interval. The overlapping
half planes have the common anchors i and -i. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {S : Set ℂ} {G J : Type*} [Group G]


structure Slits (S : Set ℂ) (J : Type*) where
  cut : J → Set ℝ
  center : J → ℝ
  open_cut : ∀ i, IsOpen (cut i)
  convex : ∀ i, Convex ℝ (cut i)
  mem : ∀ i, center i ∈ cut i
  unique : ∀ i j x, x ∈ cut i → x ∈ cut j → i = j
  covered : ∀ z : ℂ, z ∈ S ↔ z.im ≠ 0 ∨ ∃ i, z.re ∈ cut i

namespace Slits

variable (D : Slits S J)

def upper : S := ⟨Complex.I,(D.covered _).mpr (Or.inl (by simp))⟩
def lower : S := ⟨-Complex.I,(D.covered _).mpr (Or.inl (by simp))⟩

def region (i : J) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ D.cut i}

def U (i : J) : Set S := Subtype.val ⁻¹' D.region i

theorem region_sub (i : J) : D.region i ⊆ S := by
  intro z hz
  apply (D.covered z).mpr
  exact hz.imp_right (fun h => ⟨i,h⟩)

theorem cv (i : J) : StarConvex ℝ (D.center i : ℂ) (D.region i) := by
  intro z hz a b ha hb h
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by simpa [hb0] using h
    rw [hb0,ha1,one_smul,zero_smul,add_zero]
    exact Or.inr (by simp [D.mem i])
  rcases hz with hz|hz
  · left
    simpa only [Complex.add_im,Complex.smul_im,Complex.ofReal_im,mul_zero,zero_add,smul_eq_mul]
      using mul_ne_zero hb0 hz
  · right
    simpa only [Complex.add_re,Complex.smul_re,Complex.ofReal_re]
      using (D.convex i) (D.mem i) hz ha hb h

theorem up (i : J) : D.upper ∈ D.U i := Or.inl (by simp [upper])
theorem down (i : J) : D.lower ∈ D.U i := Or.inl (by simp [lower])

theorem op (i : J) : IsOpen (D.U i) :=
  ((isOpen_ne_fun Complex.continuous_im continuous_const).union
    ((D.open_cut i).preimage Complex.continuous_re)).preimage continuous_subtype_val

theorem hit (i j : J) (ij : i ≠ j) (z : S) (hi : z ∈ D.U i) (hj : z ∈ D.U j) :
    z.val.im ≠ 0 := by
  intro hz
  exact ij (D.unique i j _ (hi.resolve_left (not_ne_iff.mpr hz)) (hj.resolve_left (not_ne_iff.mpr hz)))

theorem cov [Nonempty J] (x : S) : ∃ i, x ∈ D.U i := by
  obtain ⟨j⟩ := ‹Nonempty J›
  rcases (D.covered _).mp x.property with h|⟨i,hi⟩
  · exact ⟨j,Or.inl h⟩
  · exact ⟨i,Or.inr hi⟩

theorem in_subtype {A : Set ℂ} {x y : S} {B : Set S}
    (path : JoinedIn A x.val y.val) (sub : A ⊆ S) (incl : ∀ z : S, z.val ∈ A → z ∈ B) :
    JoinedIn B x y := by
  obtain ⟨p,hp⟩ := path
  exact ⟨⟨⟨fun t => ⟨p t,sub (hp t)⟩,p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩,fun t => incl _ (hp t)⟩

theorem accessible (i : J) (x : S) (hx : x ∈ D.U i) : JoinedIn (D.U i) D.upper x := by
  have conn := (D.cv i).isPathConnected (Or.inr (show (D.center i : ℂ).re ∈ D.cut i by
    simpa using D.mem i))
  exact in_subtype (conn.joinedIn _ (D.up i) _ hx) (D.region_sub i) (fun _ h => h)

theorem simple (i : J) {x : S} (a b : Path D.upper x)
    (ha : Set.range a ⊆ D.U i) (hb : Set.range b ⊆ D.U i) : a.Homotopic b := by
  letI : ContractibleSpace (D.region i) :=
    (D.cv i).contractibleSpace ⟨D.upper.val,D.up i⟩
  let f : C(D.region i,S) := ⟨fun t => ⟨t.val,D.region_sub i t.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  let p (γ : Path D.upper x) (h : Set.range γ ⊆ D.U i) :
      Path (⟨D.upper.val,D.up i⟩ : D.region i) (⟨x.val,ha a.target_mem_range⟩ : D.region i) :=
    ⟨⟨fun t => ⟨(γ t).val,h (mem_range_self t)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
       Subtype.ext (congrArg (fun z : S => z.val) γ.source),Subtype.ext (congrArg (fun z : S => z.val) γ.target)⟩
  exact (SimplyConnectedSpace.paths_homotopic (p a ha) (p b hb)).map f

theorem overlap (i j : J) (ij : i ≠ j) (x : S) (hi : x ∈ D.U i) (hj : x ∈ D.U j) :
    JoinedIn (D.U i ∩ D.U j) x D.upper ∨ JoinedIn (D.U i ∩ D.U j) x D.lower := by
  rcases lt_or_gt_of_ne (D.hit i j ij x hi hj) with h|h
  · have cv : Convex ℝ {z : ℂ | z.im < 0} := convex_halfSpace_lt Complex.imLm.isLinear 0
    have path := cv.isPathConnected ⟨x.val,h⟩
    exact Or.inr (in_subtype (path.joinedIn _ h D.lower.val (by simp [lower]))
      (fun z hz => (D.covered z).mpr (Or.inl (ne_of_lt hz)))
      (fun z hz => ⟨Or.inl (ne_of_lt hz),Or.inl (ne_of_lt hz)⟩))
  · have cv : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_gt Complex.imLm.isLinear 0
    have path := cv.isPathConnected ⟨x.val,h⟩
    exact Or.inl (in_subtype (path.joinedIn _ h D.upper.val (by simp [upper]))
      (fun z hz => (D.covered z).mpr (Or.inl (ne_of_gt hz)))
      (fun z hz => ⟨Or.inl (ne_of_gt hz),Or.inl (ne_of_gt hz)⟩))

def channel (i : J) : Path D.upper D.lower := (D.accessible i _ (D.down i)).somePath

theorem channel_image (i : J) : Set.range (D.channel i) ⊆ D.U i :=
  Set.range_subset_iff.mpr (D.accessible i _ (D.down i)).somePath_mem

def ring (e i : J) : FundamentalGroup S D.upper :=
  PathClasses.loop ((D.channel i).trans (D.channel e).symm)

theorem generate [Nonempty J] (e : J) :
    Subgroup.closure (Set.range (D.ring e)) = ⊤ :=
  PathClasses.two_anchors D.U D.op D.cov D.accessible D.simple D.overlap
    D.channel D.channel_image e _ (fun i => Subgroup.subset_closure (Set.mem_range_self i))

end Slits
end LeanK6.PeriodMaps.Atlas
