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

public import LeanK6.ColoredSpheres.Cabling.Powers

@[expose] public section

set_option autoImplicit false

/-! §4.1. The integrals of the weight forms vanish on all twisted stable
spheres of genus zero, by induction on the number of marks. Every
generator fixes a point with a node, and the points of two boundary
strata are joined through their intersection. Hence the representations
of the motions by elements of the tensor powers are semisimple. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

namespace TwistedSpheres
variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r)

/-- The turn of the whole disk fixes a point. -/
theorem exists_total {s : ℕ} (hs : 2 ≤ s) : ∃ y : M.X s, geo r s 0 s • y = y := by
  obtain ⟨k,rfl⟩ | rfl : (∃ k, s = k+2+1) ∨ s = 2 := by
    by_cases q : s = 2
    · exact Or.inr q
    · exact Or.inl ⟨s-3,by omega⟩
  · obtain ⟨y⟩ := M.exists_point (k+2) (by omega)
    refine ⟨M.glue (t := 2) (s := k+2) (a := 0) (by omega) (by omega) M.point y,?_⟩
    have := outer_geo (r := r) (t := 2) (s := k+2) (n := k+2+1) (a := 0) (i := 0) (j := 2)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [outerCut_le le_rfl,outerCut_gt (by omega),show 2+(k+2-1) = k+2+1 by omega] at this
    rw [← this]
    exact M.outer_fixed _ _ _ (M.point_fixed _) y
  · exact ⟨M.point,M.point_fixed _⟩

/-- Every generator fixes a point. -/
theorem exists_fixed {m : ℕ} (hm : 2 ≤ m) {a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    ∃ y : M.X m, geo r m a b • y = y := by
  by_cases h₁ : b = a+1
  · subst h₁
    by_cases h₂ : m = 2
    · subst h₂; exact ⟨M.point,M.point_fixed _⟩
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2+1 := ⟨m-3,by omega⟩
    obtain ⟨x⟩ := M.exists_point (k+2) (by omega)
    by_cases h₃ : a < k+2
    · refine ⟨M.glue (t := k+2) (s := 2) (a := a) (by omega) h₃ x M.point,?_⟩
      have := inner_geo (r := r) (t := k+2) (s := 2) (n := k+2+1) (a := a) (i := 0) (j := 1)
        (by omega) h₃ (by omega) (by omega)
      rw [Nat.add_zero a] at this
      rw [← this]
      exact M.inner_fixed _ _ (by omega) x (M.point_fixed _)
    · obtain rfl : a = k+1+1 := by omega
      refine ⟨M.glue (t := k+2) (s := 2) (a := k+1) (by omega) (by omega) x M.point,?_⟩
      rw [show geo r (k+2+1) (k+1+1) (k+1+1+1) = geo r (k+2+1) (k+1+1) (k+1+2) from rfl,
        ← inner_geo (r := r) (t := k+2) (s := 2) (n := k+2+1) (a := k+1) (i := 1) (j := 2)
          (by omega) (by omega) (by omega) (by omega)]
      exact M.inner_fixed _ _ (by omega) x (M.point_fixed _)
  · obtain ⟨s,rfl⟩ : ∃ s, b = a+s := ⟨b-a,by omega⟩
    obtain ⟨y,hy⟩ := M.exists_total (s := s) (by omega)
    by_cases h₂ : s = m
    · subst h₂
      obtain rfl : a = 0 := by omega
      rw [Nat.zero_add]
      exact ⟨y,hy⟩
    obtain ⟨x⟩ := M.exists_point (m+1-s) (by omega)
    refine ⟨M.glue (t := m+1-s) (s := s) (a := a) (by omega) (by omega) x y,?_⟩
    have := inner_geo (r := r) (t := m+1-s) (s := s) (n := m) (a := a) (i := 0) (j := s)
      (by omega) (by omega) (by omega) le_rfl
    rw [Nat.add_zero a] at this
    rw [← this]
    exact M.inner_fixed _ _ (by omega) x hy
end TwistedSpheres

namespace Powers
variable {h : Theory} {r : ℕ} {M : TwistedSpheres h r} (W : Weights M) (P : Powers r)

/-- The step of the induction on the number of marks. -/
theorem w_succ {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ x y : M.X (k+1), P.w W (Nat.le_succ_of_le hk) x y = 0) (x y : M.X (k+1+1)) :
    P.w W (Nat.le_succ_of_le (Nat.le_succ_of_le hk)) x y = 0 := by
  -- the two kinds of boundary strata
  have G (y y' : M.X (k+1)) : P.w W (m := k+1+1) (by omega)
      (M.glue (t := 2) (s := k+1) (n := k+1+1) (a := 0) (by omega) (by omega) M.point y)
      (M.glue (t := 2) (s := k+1) (n := k+1+1) (a := 0) (by omega) (by omega) M.point y') = 0 := by
    rw [P.w_left W (by omega),ih,map_zero]
  have F (c : ℕ) (hc : c < k+1) (v v' : M.X (k+1)) : P.w W (m := k+1+1) (by omega)
      (M.glue (t := k+1) (s := 2) (n := k+1+1) (a := c) (by omega) hc v M.point)
      (M.glue (t := k+1) (s := 2) (n := k+1+1) (a := c) (by omega) hc v' M.point) = 0 := by
    rw [P.w_double W (by omega) hc,ih,map_zero]
  obtain ⟨z⟩ := M.exists_point k hk
  -- the base point in the intersection of strata
  let y₀ (c : ℕ) (hc : c < k) : M.X (k+1) :=
    M.glue (t := k) (s := 2) (n := k+1) (a := c) (by omega) hc z M.point
  let x₀ : M.X (k+1+1) := M.glue (t := 2) (s := k+1) (n := k+1+1) (a := 0) (by omega) (by omega)
    M.point (y₀ 0 (by omega))
  have semi : Semisimple (regular (P.rho (k+1+1))) := by
    refine W.semisimple_of_fixed (by omega) x₀ _ (geo_generate (r := r) (m := k+1+1)) _ _ _ rfl ?_
    rintro _ ⟨a,b,hab,hb,rfl⟩
    suffices q : ∃ x, geo r (k+1+1) a b • x = x ∧ P.w W (by omega) x₀ x = 0 by
      obtain ⟨x,h₁,h₂⟩ := q
      refine ⟨x,h₁,LinearMap.ext fun b => ?_⟩
      have h₂' : W.val (by omega) (P.rho (k+1+1)) x₀ x = 0 := h₂
      rw [W.val_mul,h₂',zero_mul,LinearMap.zero_apply]
    by_cases h₁ : b ≤ k+1
    · obtain ⟨y,hy⟩ := M.exists_fixed (m := k+1) (by omega) hab h₁
      refine ⟨_,?_,G _ y⟩
      have := inner_geo (r := r) (t := 2) (s := k+1) (n := k+1+1) (a := 0) (by omega) (by omega)
        hab h₁
      rw [Nat.zero_add,Nat.zero_add] at this
      rw [← this]
      exact M.inner_fixed _ _ (by omega) _ hy
    obtain rfl : b = k+1+1 := by omega
    have outer (i : ℕ) (hi : i < 2) : geo r (k+1+1) (outerCut 0 (k+1) i) (k+1+1) • x₀ = x₀ := by
      have := outer_geo (r := r) (t := 2) (s := k+1) (n := k+1+1) (a := 0) (i := i) (j := 2)
        (by omega) (by omega) (by omega) hi (by omega)
      rw [outerCut_gt (j := 2) (by omega),show 2+(k+1-1) = k+1+1 by omega] at this
      rw [← this]
      exact M.outer_fixed _ _ _ (M.point_fixed _) _
    by_cases h₂ : a = 0
    · subst h₂
      exact ⟨x₀,outer 0 (by omega),W.val_self _ _ _⟩
    by_cases h₃ : a = k+1
    · subst h₃
      have := outer 1 (by omega)
      rw [outerCut_gt (by omega),show 1+(k+1-1) = k+1 by omega] at this
      exact ⟨x₀,this,W.val_self _ _ _⟩
    -- a disk which contains the last mark: go through the intersection of two strata
    obtain ⟨c,a',hc,ha',cut⟩ : ∃ c a', c < k ∧ a' < k+1 ∧ outerCut (0+c) 2 a' = a := by
      by_cases h₄ : a < k
      · exact ⟨a,a,h₄,by omega,outerCut_le (by omega)⟩
      · exact ⟨0,a-1,by omega,by omega,by rw [outerCut_gt (by omega)]; omega⟩
    obtain ⟨v,hv⟩ := M.exists_fixed (m := k+1) (by omega) ha' le_rfl
    refine ⟨M.glue (t := k+1) (s := 2) (a := 0+c) (by omega) (by omega) v M.point,?_,?_⟩
    · have := outer_geo (r := r) (t := k+1) (s := 2) (n := k+1+1) (a := 0+c) (by omega) (by omega)
        (by omega) ha' le_rfl
      rw [cut,outerCut_gt (j := k+1) (by omega)] at this
      rw [show geo r (k+1+1) a (k+1+1) = geo r (k+1+1) a (k+1+(2-1)) from rfl,← this]
      exact M.outer_fixed _ _ _ hv _
    · have joint := M.nested (t := 2) (s := k) (u := 2) (m := k+1) (l := k+1) (n := k+1+1) (a := 0)
        (b := c) (by omega) (by omega) (by omega) (by omega) (by omega) hc (by omega) (by omega)
        M.point z M.point
      have s₁ := G (y₀ 0 (by omega)) (y₀ c hc)
      have s₂ := F (0+c) (by omega)
        (M.glue (t := 2) (s := k) (n := k+1) (a := 0) (by omega) (by omega) M.point z) v
      rw [← joint] at s₂
      exact (W.val_add _ _ x₀ (M.glue (t := 2) (s := k+1) (n := k+1+1) (a := 0) (by omega) (by omega)
        M.point (y₀ c hc)) _).symm.trans ((congrArg₂ (· + ·) s₁ s₂).trans (add_zero 0))
  exact congrArg (fun T : Module.End ℂ (P.B (k+1+1)) => T 1) (W.zero (by omega) _ semi x y)

variable [NeZero r] (K : RealChambers M)

include K in
/-- The integrals vanish on all twisted stable spheres. -/
theorem w_zero {m : ℕ} (hm : 2 ≤ m) (x y : M.X m) : P.w W hm x y = 0 := by
  obtain rfl | hm' : m = 2 ∨ 3 ≤ m := by omega
  · rw [M.single x,M.single y]
    exact W.val_self _ _ _
  induction m, hm' using Nat.le_induction with
  | base => exact P.three W K x y
  | succ m h₃ ih =>
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
    exact P.w_succ W (by omega) (fun x y => ih (by omega) x y) x y

include W K in
/-- §4.1. The representations of the motions by elements of the tensor powers are semisimple. -/
theorem semisimple {m : ℕ} (hm : 2 ≤ m) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (π : P.B m →ₐ[ℂ] Module.End ℂ V) (σ : Twisted m r →* Module.End ℂ V)
    (e : ∀ g, σ g = π (P.rho m g)) : Semisimple σ := by
  obtain ⟨x₀⟩ := M.exists_point m hm
  refine W.semisimple_of_fixed hm x₀ _ (geo_generate (r := r) (m := m)) _ V σ rfl ?_
  rintro _ ⟨a,b,hab,hb,rfl⟩
  obtain ⟨x,hx⟩ := M.exists_fixed hm hab hb
  refine ⟨x,hx,?_⟩
  have zero : W.val hm (P.rho m) x₀ x = 0 := P.w_zero W K hm x₀ x
  rw [W.val_rep hm (P.rho m) π σ e,zero,map_zero]

end Powers
end LeanK6.PeriodMaps.Harmonic
end
