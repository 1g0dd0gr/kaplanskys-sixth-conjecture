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

public import LeanK6.SphereIntegrality.HarmonicMaps.Bary
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Barycentres of averages

An average is a normalized monotone linear functional on the continuous functions
of a metric space which only depends on the values on a bounded set, such as the
integral for a probability measure with bounded support. In a proper space of
nonpositive curvature it has a barycentre, and Jensen's inequality holds. -/
noncomputable section
namespace HarmonicMaps
open Filter Topology MeasureTheory

/-- A normalized monotone linear functional on continuous functions, supported in `B`. -/
structure Avg (Y : Type*) [MetricSpace Y] where
  L : (Y → ℝ) → ℝ
  B : Set Y
  bdd : Bornology.IsBounded B
  add : ∀ f g, Continuous f → Continuous g → L (fun y => f y+g y) = L f+L g
  mul : ∀ (c : ℝ) f, Continuous f → L (fun y => c*f y) = c*L f
  mono : ∀ f g, Continuous f → Continuous g → (∀ y ∈ B, f y ≤ g y) → L f ≤ L g
  one : L (fun _ => 1) = 1

namespace Avg
variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] (A : Avg Y)

theorem const (c : ℝ) : A.L (fun _ => c) = c := by
  have := A.mul c (fun _ => 1) continuous_const
  simpa only [mul_one, A.one] using this

theorem ne : A.B.Nonempty := by
  by_contra no
  rw [Set.not_nonempty_iff_eq_empty] at no
  have := A.mono (fun _ => 1) (fun _ => 0) continuous_const continuous_const (by simp [no])
  rw [A.const, A.const] at this
  exact absurd this (by norm_num)

theorem le_of {f : Y → ℝ} (cf : Continuous f) {c : ℝ} (h : ∀ y ∈ A.B, f y ≤ c) : A.L f ≤ c :=
  (A.mono f _ cf continuous_const h).trans_eq (A.const c)

theorem ge_of {f : Y → ℝ} (cf : Continuous f) {c : ℝ} (h : ∀ y ∈ A.B, c ≤ f y) : c ≤ A.L f :=
  (A.const c).symm.trans_le (A.mono _ f continuous_const cf h)

/-- The image of an average. -/
def map (f : Y → Z) (cf : Continuous f) (hB : Bornology.IsBounded (f '' A.B)) : Avg Z where
  L g := A.L fun y => g (f y)
  B := f '' A.B
  bdd := hB
  add _ _ cg ch := A.add _ _ (cg.comp cf) (ch.comp cf)
  mul c _ cg := A.mul c _ (cg.comp cf)
  mono _ _ cg ch le := A.mono _ _ (cg.comp cf) (ch.comp cf) fun y hy => le _ ⟨y, hy, rfl⟩
  one := A.one

/-- The mixture of an average with a point. -/
def mix (ε : ℝ) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (v : Y) : Avg Y where
  L f := (1-ε)*A.L f+ε*f v
  B := insert v A.B
  bdd := A.bdd.insert v
  add f g cf cg := by rw [A.add f g cf cg]; ring
  mul c f cf := by rw [A.mul c f cf]; ring
  mono f g cf cg le := add_le_add
    (mul_le_mul_of_nonneg_left (A.mono f g cf cg fun y hy => le y (Set.mem_insert_of_mem v hy)) (by linarith))
    (mul_le_mul_of_nonneg_left (le v (Set.mem_insert v _)) ε0)
  one := by rw [A.one]; ring

/-- The average for a probability measure. -/
def ofMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Ω → Y)
    (hp : AEStronglyMeasurable p ν) (B : Set Y) (cB : IsCompact B) (h : ∀ᵐ ω ∂ν, p ω ∈ B) : Avg Y :=
  have int : ∀ f : Y → ℝ, Continuous f → Integrable (fun ω => f (p ω)) ν := fun f cf => by
    obtain ⟨C, hC⟩ := cB.exists_bound_of_continuousOn cf.continuousOn
    exact Integrable.of_bound (cf.comp_aestronglyMeasurable hp) C (h.mono fun ω hω => hC _ hω)
  { L := fun f => ∫ ω, f (p ω) ∂ν
    B := B
    bdd := cB.isBounded
    add := fun f g cf cg => integral_add (int f cf) (int g cg)
    mul := fun c f _ => integral_const_mul c _
    mono := fun f g cf cg le => integral_mono_ae (int f cf) (int g cg) (h.mono fun ω hω => le _ hω)
    one := by simp }

section Bary
variable [Hadamard Y] [Hadamard Z]

/-- `m` is a barycentre of the average. -/
def IsBar (m : Y) : Prop := ∀ x, A.L (fun y => dist m y^2) ≤ A.L (fun y => dist x y^2)

theorem sq_cont (x : Y) : Continuous fun y => dist x y^2 := by fun_prop

theorem exists_bar [ProperSpace Y] : ∃ m, A.IsBar m := by
  obtain ⟨o, ho⟩ := A.ne
  obtain ⟨R, hR⟩ := A.bdd.subset_closedBall o
  have R0 : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR ho))
  let Φ (x : Y) : ℝ := A.L fun y => dist x y^2
  have diff (x x' : Y) : Φ x-Φ x' ≤ dist x x'*(dist x o+dist x' o+2*R) := by
    have h : ∀ y ∈ A.B, dist x y^2 ≤ dist x' y^2+dist x x'*(dist x o+dist x' o+2*R) := fun y hy => by
      have h₁ := dist_triangle x x' y
      have h₂ := dist_triangle x o y
      have h₃ := dist_triangle x' o y
      have h₄ := Metric.mem_closedBall'.mp (hR hy)
      have := dist_nonneg (x := x) (y := x')
      have := dist_nonneg (x := x) (y := y)
      have := dist_nonneg (x := x') (y := y)
      nlinarith
    have := A.mono _ (fun y => dist x' y^2+dist x x'*(dist x o+dist x' o+2*R)) (sq_cont x) (by fun_prop) h
    rw [A.add _ _ (sq_cont x') continuous_const, A.const] at this
    simp only [Φ]; linarith
  have cΦ : Continuous Φ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun x' => ?_)
      (g := fun x' => dist x' x*(dist x' o+dist x o+2*R)) ?_
    · rw [Real.dist_eq, abs_le]
      have h₁ := diff x' x
      have h₂ := diff x x'
      rw [dist_comm x x', add_comm (dist x o)] at h₂
      constructor <;> linarith
    · have : Continuous fun x' => dist x' x*(dist x' o+dist x o+2*R) := by fun_prop
      have := this.tendsto x
      rwa [dist_self, zero_mul] at this
  obtain ⟨m, -, hm⟩ := (isCompact_closedBall o (2*R)).exists_isMinOn
    ⟨o, Metric.mem_closedBall_self (by positivity)⟩ cΦ.continuousOn
  refine ⟨m, fun x => ?_⟩
  by_cases hx : dist x o ≤ 2*R
  · exact hm (Metric.mem_closedBall.mpr hx)
  · have h₁ : Φ m ≤ Φ o := hm (Metric.mem_closedBall_self (by positivity))
    have h₂ : Φ o ≤ R^2 := A.le_of (sq_cont o) fun y hy =>
      pow_le_pow_left₀ dist_nonneg (Metric.mem_closedBall'.mp (hR hy)) 2
    have h₃ : R^2 ≤ Φ x := A.ge_of (sq_cont x) fun y hy => by
      refine pow_le_pow_left₀ R0 ?_ 2
      have := dist_triangle x y o
      have := Metric.mem_closedBall.mp (hR hy)
      linarith
    exact h₁.trans (h₂.trans h₃)

variable {A}

/-- The inequality of the variance. -/
theorem IsBar.var {m : Y} (hm : A.IsBar m) (x : Y) :
    dist m x^2+A.L (fun y => dist m y^2) ≤ A.L fun y => dist x y^2 := by
  have step (k : ℕ) : (1-(1/2)^k)*dist m x^2+A.L (fun y => dist m y^2) ≤ A.L fun y => dist x y^2 := by
    have t : (0 : ℝ) < (1/2)^k := by positivity
    set s : ℝ := (1/2)^k with hs
    have h₁ := hm (near m x k)
    have h₂ : A.L (fun y => dist (near m x k) y^2) ≤
        A.L fun y => ((1-s)*dist m y^2+s*dist x y^2)+-(s*(1-s)*dist m x^2) :=
      A.mono _ _ (sq_cont _) (by fun_prop) fun y _ => by
        have := near_sq m x y k
        rw [← hs] at this
        linarith
    rw [A.add _ _ (by fun_prop) (by fun_prop), A.add _ _ (by fun_prop) (by fun_prop), A.mul _ _ (sq_cont m),
      A.mul _ _ (sq_cont x), A.const] at h₂
    refine le_of_mul_le_mul_left ?_ t
    linarith
  have lim : Tendsto (fun k : ℕ => (1-(1/2)^k)*dist m x^2+A.L (fun y => dist m y^2)) atTop
      (𝓝 ((1-0)*dist m x^2+A.L (fun y => dist m y^2))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1/2 : ℝ) < 1)).const_sub 1).mul_const _
      ).add_const _
  have := le_of_tendsto' lim step
  linarith

theorem IsBar.unique {m m' : Y} (hm : A.IsBar m) (hm' : A.IsBar m') : m = m' := by
  have h₁ := hm.var m'
  have h₂ := hm' m
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- The barycentre lies in the closed convex sets which contain the support. -/
theorem IsBar.mem [ProperSpace Y] {m : Y} (hm : A.IsBar m) {C : Set Y} (cl : IsClosed C) (hC : Conv C)
    (sub : A.B ⊆ C) : m ∈ C := by
  obtain ⟨q, hq, least⟩ := exists_proj cl (A.ne.mono sub) m
  have h := A.mono (fun y => dist q m^2+dist q y^2) (fun y => dist m y^2) (by fun_prop) (sq_cont m) fun y hy => by
    have := obtuse hC hq least (sub hy)
    rwa [dist_comm y m] at this
  rw [A.add _ _ continuous_const (sq_cont q), A.const] at h
  have := hm q
  have z : dist q m^2 ≤ 0 := by linarith
  rw [← dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm z (sq_nonneg _)))]
  exact hq

/-- Jensen's inequality. -/
theorem IsBar.jensen [ProperSpace Y] {m : Y} (hm : A.IsBar m) {F : Y → ℝ} (cF : Continuous F) (hF : ConvFun F) :
    F m ≤ A.L F := by
  let c := A.L F
  let g : Y → WithLp 2 (Y × ℝ) := fun y => WithLp.toLp 2 (y, F y)
  have cg : Continuous g := (WithLp.prod_continuous_toLp 2 Y ℝ).comp (continuous_id.prodMk cF)
  have hB : Bornology.IsBounded (g '' A.B) :=
    (A.bdd.isCompact_closure.image cg).isBounded.subset (Set.image_mono subset_closure)
  let C : Set (WithLp 2 (Y × ℝ)) := {x | F x.fst ≤ x.snd}
  have hb : (A.map g cg hB).IsBar (WithLp.toLp 2 (m, c)) := fun x => by
    have e (z : WithLp 2 (Y × ℝ)) : (A.map g cg hB).L (fun y => dist z y^2) =
        A.L (fun y => dist z.fst y^2)+((z.snd-c)^2+(A.L (fun y => F y^2)-c^2)) := by
      change A.L (fun y => dist z (g y)^2) = _
      have : (fun y => dist z (g y)^2) = fun y => dist z.fst y^2+((z.snd^2+-(2*z.snd)*F y)+F y^2) := funext fun y => by
        rw [prod_sq, Real.dist_eq, sq_abs]; simp only [g, WithLp.toLp_fst, WithLp.toLp_snd]; ring
      rw [this, A.add _ _ (sq_cont _) (by fun_prop), A.add _ _ (by fun_prop) (by fun_prop),
        A.add _ _ (by fun_prop) (by fun_prop), A.const, A.mul _ _ cF]
      ring
    rw [e, e]
    have := hm x.fst
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_self]
    nlinarith [sq_nonneg (x.snd-c)]
  have cl : IsClosed C := isClosed_le (cF.comp (WithLp.continuous_fst 2 _ _)) (WithLp.continuous_snd 2 _ _)
  exact hb.mem (C := C) cl (fun x hx y hy => by
    have hx : F x.fst ≤ x.snd := hx
    have hy : F y.fst ≤ y.snd := hy
    change F (mid x.fst y.fst) ≤ (1/2 : ℝ) • (x.snd+y.snd)
    rw [smul_eq_mul]
    linarith [hF x.fst y.fst]) (by rintro _ ⟨y, -, rfl⟩; exact le_refl (F y))

/-- The barycentre of a coupling is the pair of the barycentres. -/
theorem IsBar.pair {A' : Avg Z} (T : Avg (WithLp 2 (Y × Z))) (h₁ : ∀ f : Y → ℝ, Continuous f → T.L (fun x => f x.fst) = A.L f)
    (h₂ : ∀ f : Z → ℝ, Continuous f → T.L (fun x => f x.snd) = A'.L f) {m : Y} {l : Z} (hm : A.IsBar m) (hl : A'.IsBar l) :
    T.IsBar (WithLp.toLp 2 (m, l)) := fun x => by
  have c₁ (a : Y) : Continuous fun z : WithLp 2 (Y × Z) => dist a z.fst^2 :=
    (continuous_const.dist (WithLp.continuous_fst 2 _ _)).pow 2
  have c₂ (a : Z) : Continuous fun z : WithLp 2 (Y × Z) => dist a z.snd^2 :=
    (continuous_const.dist (WithLp.continuous_snd 2 _ _)).pow 2
  simp only [prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]
  rw [T.add _ _ (c₁ _) (c₂ _), T.add _ _ (c₁ _) (c₂ _), h₁ _ (sq_cont m), h₂ _ (sq_cont l), h₁ _ (sq_cont x.fst),
    h₂ _ (sq_cont x.snd)]
  exact add_le_add (hm _) (hl _)

/-- The inequality for the sides and the diagonals of a quadrilateral. -/
theorem quad (a b c d : Y) : dist a c^2+dist b d^2 ≤ dist a b^2+dist b c^2+dist c d^2+dist d a^2 := by
  have h₁ := cat a c b
  have h₂ := cat a c d
  have h₃ := dist_triangle b (mid a c) d
  rw [dist_comm b (mid a c)] at h₃
  rw [dist_comm d a, dist_comm b c]
  have := dist_nonneg (x := mid a c) (y := b)
  have := dist_nonneg (x := mid a c) (y := d)
  have := dist_nonneg (x := b) (y := d)
  nlinarith [sq_nonneg (dist (mid a c) b-dist (mid a c) d)]
end Bary
end Avg
end HarmonicMaps
