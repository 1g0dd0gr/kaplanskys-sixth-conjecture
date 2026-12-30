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

public import LeanK6.SphereIntegrality.HarmonicMaps.Vanish
public import LeanK6.SphereIntegrality.HarmonicMaps.Rado
public import LeanK6.SphereIntegrality.HarmonicMaps.Zeros
public import Mathlib.GroupTheory.CosetCover

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The power sums of the sheets are holomorphic

The points where the number of sheets jumps lie in the zeros of holomorphic
functions which are not locally zero. -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Local
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The complex linear form with a given real part. -/
def hol (L : E →L[ℝ] ℝ) : E →L[ℂ] ℂ where
  toFun v := (L v : ℂ)-Complex.I*(L (Complex.I • v) : ℂ)
  map_add' v w := by simp only [smul_add, map_add]; push_cast; ring
  map_smul' a v := by
    have e (v : E) : L (a • v) = a.re*L v+a.im*L (Complex.I • v) := by
      have h : a • v = a.re • v+a.im • Complex.I • v := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
      rw [h, map_add, map_smul, map_smul]; rfl
    have f : L (Complex.I • Complex.I • v) = -L v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    rw [smul_comm Complex.I a, e, e, f, RingHom.id_apply, smul_eq_mul]
    push_cast
    conv_rhs => rw [← Complex.re_add_im a]
    linear_combination ((a.im : ℂ)*L (Complex.I • v))*Complex.I_mul_I
  cont := by fun_prop

theorem hol_apply (L : E →L[ℝ] ℝ) (v : E) : hol L v = (L v : ℂ)-Complex.I*(L (Complex.I • v) : ℂ) := rfl

theorem hol_re (L : E →L[ℝ] ℝ) (v : E) : (hol L v).re = L v := by simp [hol_apply]

theorem hol_injective : Function.Injective (hol (E := E)) := fun L L' h => by
  ext v
  rw [← hol_re, h, hol_re]

theorem hol_continuous (v : E) : Continuous fun L : E →L[ℝ] ℝ => hol L v := by
  simp only [hol_apply]; fun_prop

/-- The form of a function with vanishing complex Hessian is holomorphic. -/
theorem hol_smooth {f : E → ℝ} {y : E} (sf : ContDiffAt ℝ ∞ f y) (h : ∀ᶠ z in 𝓝 y, levi f z = 0) :
    ∀ᶠ x in 𝓝 y, ∀ v, ContDiffAt ℂ ∞ (fun z => hol (fderiv ℝ f z) v) x := by
  obtain ⟨O, sub, oO, yO⟩ := _root_.mem_nhds_iff.mp (((sf.of_le two_inf).eventually two_finite).and h)
  filter_upwards [oO.mem_nhds yO] with x hx v
  have sG : ∀ z ∈ O, ContDiffAt ℝ 1 (fun z => hol (fderiv ℝ f z) v) z := fun z hz => by
    have d : ContDiffAt ℝ 1 (fderiv ℝ f) z := (sub hz).1.fderiv_right (by norm_num)
    have c (w : E) : ContDiffAt ℝ 1 (fun z => ((fderiv ℝ f z w : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (d.clm_apply contDiffAt_const)
    exact (c v).sub (contDiffAt_const.mul (c (Complex.I • v)))
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine holo_up oO sG (fun z hz => ?_) hx
  have H := hess_deriv ((sub hz).1)
  have d (w : E) : HasFDerivAt (fun z => ((fderiv ℝ f z w : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((hess f z).flip w)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (H.clm_apply (hasFDerivAt_const w z) |>.congr_fderiv (by ext u; simp))
  have D := (d v).sub ((d (Complex.I • v)).const_mul Complex.I)
  have l0 (u w : E) : hess f z u w+hess f z (Complex.I • u) (Complex.I • w) = 0 := by
    rw [← levi_apply, (sub hz).2]; rfl
  have t (u : E) : hess f z (Complex.I • u) v = hess f z u (Complex.I • v) := by
    have := l0 u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at this
    linarith
  let L : E →L[ℂ] ℂ := hol ((hess f z).flip v)
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := L) D ?_).differentiableAt
  ext u
  change (hess f z u v : ℂ)-Complex.I*(hess f z (Complex.I • u) v : ℂ) = (hess f z u v : ℂ)-Complex.I*(hess f z u (Complex.I • v) : ℂ)
  rw [t]

/-- Equal power sums of forms give the same forms. -/
theorem forms_same {k k' : ℕ} {m : Fin k → ℕ} {m' : Fin k' → ℕ} {W : Fin k → E →L[ℂ] ℂ} {W' : Fin k' → E →L[ℂ] ℂ}
    (pos : ∀ l, 0 < m' l) (h : ∀ (j : ℕ) (v : E), ∑ l, (m' l : ℂ)*W' l v^j = ∑ l, (m l : ℂ)*W l v^j) (a : Fin k') :
    ∃ l, W' a = W l := by
  classical
  by_contra no
  push Not at no
  let s : Finset (Subspace ℂ E) := univ.image fun l => LinearMap.ker ((W' a-W l : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ)
  have ns : ⊤ ∉ s := fun q => by
    obtain ⟨l, -, hl⟩ := Finset.mem_image.mp q
    refine no l (ContinuousLinearMap.ext fun v => ?_)
    have : v ∈ LinearMap.ker ((W' a-W l : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ) := by rw [hl]; trivial
    exact sub_eq_zero.mp this
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).mp (Subspace.biUnion_ne_univ_of_top_notMem ns)
  have ne (l) : W l v ≠ W' a v := fun e => hv (by
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
    change W' a v-W l v = 0
    rw [e, sub_self])
  have poly (Q : Polynomial ℂ) : ∑ l, (m' l : ℂ)*Q.eval (W' l v) = ∑ l, (m l : ℂ)*Q.eval (W l v) := by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := univ (α := Fin k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrArg (Q.coeff j*·) (h j v)
    simp only [Finset.mul_sum] at this
    calc _ = _ := Finset.sum_congr rfl fun l _ => by ring
      _ = _ := this
      _ = _ := Finset.sum_congr rfl fun l _ => by ring
  let c := W' a v
  let T : Finset ℂ := ((univ.image fun l => W l v) ∪ (univ.image fun l => W' l v)).erase c
  let Q : Polynomial ℂ := ∏ t ∈ T, (Polynomial.X-Polynomial.C t)
  have Q0 {t : ℂ} (ht : t ∈ T) : Q.eval t = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  have Qc : Q.eval c ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    simpa [sub_ne_zero] using (Finset.ne_of_mem_erase ht).symm
  have p := poly Q
  rw [Finset.sum_eq_zero (f := fun l => (m l : ℂ)*Q.eval (W l v)) fun l _ => by
    rw [Q0 (Finset.mem_erase.mpr ⟨ne l, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩), mul_zero]] at p
  have e : ∀ l, (m' l : ℂ)*Q.eval (W' l v) = ((if W' l v = c then m' l else 0 : ℕ) : ℂ)*Q.eval c := fun l => by
    split_ifs with q
    · rw [q]
    · rw [Q0 (Finset.mem_erase.mpr ⟨q, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩)]; simp
  rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_mul, ← Nat.cast_sum] at p
  have z := Nat.cast_eq_zero.mp ((mul_eq_zero.mp p).resolve_right Qc)
  have := (Finset.sum_eq_zero_iff.mp z) a (Finset.mem_univ a)
  rw [ite_eq_left rfl] at this
  exact (pos a).ne' this
end Local

section Sum
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem hol_smul (r : ℝ) (L : E →L[ℝ] ℝ) (v : E) : hol (r • L) v = r*hol L v := by
  simp only [hol_apply, _root_.smul_apply, smul_eq_mul]; push_cast; ring

/-- The power sums of the sheets. -/
def Sheets.psum (D : Sheets E) (k : ℕ) (v x : E) : ℂ := ∑ l, (D.m l : ℂ)*hol (D.wt l x) v^k

theorem Sheets.psum_smooth {D : Sheets E} {y : E} (s : ∀ l, ContDiffAt ℝ ∞ (D.Q l) y)
    (h : ∀ l, ∀ᶠ z in 𝓝 y, levi (D.Q l) z = 0) : ∀ᶠ x in 𝓝 y, ∀ k v, ContDiffAt ℂ ∞ (D.psum k v) x := by
  filter_upwards [eventually_all.mpr fun l => hol_smooth (s l) (h l)] with x hx k v
  refine ContDiffAt.sum fun l _ => contDiffAt_const.mul (ContDiffAt.pow ?_ k)
  simp only [Sheets.wt, hol_smul]
  exact contDiffAt_const.mul (hx l v)

/-- With the same number of sheets the refinement is an equality. -/
theorem Finer.same {D D' : Sheets E} {x : E} {ε : ℝ} (h : Finer D x D' ε) (pos : ∀ l, 0 < D.m l) :
    D.k ≤ D'.k ∧ (D'.k = D.k → ∀ᶠ z in 𝓝 x, (∀ l', ∃ l, D'.wt l' z = D.wt l z) ∧
      ∀ k v, D'.psum k v z = D.psum k v z) := by
  obtain ⟨g, mg, dg, -⟩ := h
  have sg : Function.Surjective g := fun l => by
    have := pos l
    rw [mg l] at this
    obtain ⟨l', hl', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero this.ne'
    exact ⟨l', (Finset.mem_filter.mp hl').2⟩
  refine ⟨by simpa using Fintype.card_le_of_surjective g sg, fun e => ?_⟩
  have bg : Function.Bijective g := (Fintype.bijective_iff_surjective_and_card g).mpr ⟨sg, by simpa using e⟩
  have fib (l') : (univ.filter fun a => g a = g l') = {l'} := by
    ext a; simpa using bg.1.eq_iff
  have mm (l') : D.m (g l') = D'.m l' := by rw [mg, fib, Finset.sum_singleton]
  filter_upwards [dg] with z hz
  have w (l') : D'.wt l' z = D.wt (g l') z := by
    rw [Sheets.wt, Sheets.wt, mm, hz, fib, Finset.sum_singleton]
  refine ⟨fun l' => ⟨g l', w l'⟩, fun k v => ?_⟩
  unfold Sheets.psum
  rw [← (Equiv.ofBijective g bg).sum_comp]
  exact Finset.sum_congr rfl fun l' _ => by rw [w, ← mm]; rfl
end Sum

namespace SheetMap
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {A : ClosedHermitianForm Γ X} {N : ℕ} (S : SheetMap A N)

theorem sum_near {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (h : S.At p y D) (k : ℕ) (v : A.E)
    {η : ℝ} (η0 : 0 < η) : ∀ᶠ x in 𝓝 y, ∀ D', S.At p x D' → ‖D'.psum k v x-D.psum k v y‖ ≤ N*η := by
  let F (L : A.E →L[ℝ] ℝ) : ℂ := hol L v^k
  have cF : Continuous F := (hol_continuous v).pow k
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > 0, ∀ l, ∀ L, ‖L-D.wt l y‖ < ε → ‖F L-F (D.wt l y)‖ < η := by
    have : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l, ∀ L, ‖L-D.wt l y‖ < ε → ‖F L-F (D.wt l y)‖ < η := by
      refine eventually_all.mpr fun l => ?_
      obtain ⟨ε, ε0, h⟩ := Metric.continuous_iff.mp cF (D.wt l y) η η0
      filter_upwards [Ioo_mem_nhdsGT ε0] with t ht L hL
      rw [← dist_eq_norm] at hL ⊢
      exact h L (hL.trans ht.2)
    obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, b, a⟩
  have cw : ∀ᶠ x in 𝓝 y, ∀ l, ‖D.wt l x-D.wt l y‖ < ε/2 := eventually_all.mpr fun l => by
    have c : ContinuousAt (D.wt l) y :=
      (((S.smooth h l).fderiv_right (m := 0) (by simp)).continuousAt).const_smul (D.m l : ℝ)⁻¹
    have := Metric.continuousAt_iff'.mp c (ε/2) (half_pos ε0)
    simpa only [dist_eq_norm] using this
  filter_upwards [cw, S.refine hy h (ε/3) (by positivity)] with x hx fx D' hD'
  obtain ⟨g, mg, -, near⟩ := fx D' hD'
  have e : D.psum k v y = ∑ l', (D'.m l' : ℂ)*F (D.wt (g l') y) := by
    unfold Sheets.psum
    rw [← Finset.sum_fiberwise univ g]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mg l, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    rw [(Finset.mem_filter.mp hl').2]
  rw [e]
  unfold Sheets.psum
  rw [← Finset.sum_sub_distrib, ← S.card hD', Nat.cast_sum, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun l' _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left (hε (g l') _ ?_).le (Nat.cast_nonneg _)
  have := norm_add_le (D'.wt l' x-D.wt (g l') x) (D.wt (g l') x-D.wt (g l') y)
  rw [sub_add_sub_cancel] at this
  linarith [near l', hx (g l')]

/-- The power sums as functions on a chart. -/
def psum (p : X) (k : ℕ) (v x : A.E) : ℂ := open Classical in if h : ∃ D, S.At p x D then h.choose.psum k v x else 0

theorem psum_eq {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (h : S.At p y D) (k : ℕ) (v : A.E) :
    S.psum p k v y = D.psum k v y := by
  have ex : ∃ D, S.At p y D := ⟨D, h⟩
  unfold psum
  rw [dite_eq_left ex]
  refine eq_of_forall_dist_le fun ε ε0 => ?_
  rw [dist_eq_norm]
  refine ((S.sum_near hy h k v (η := ε/(N+1)) (by positivity)).self_of_nhds _ ex.choose_spec).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem psum_continuous {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) (k : ℕ) (v : A.E) : ContinuousAt (S.psum p k v) y := by
  obtain ⟨D, h⟩ := S.ex p y hy
  refine Metric.continuousAt_iff'.mpr fun ε ε0 => ?_
  filter_upwards [S.sum_near hy h k v (η := ε/(N+1)) (by positivity), isOpen_ball.mem_nhds hy] with x hx mx
  obtain ⟨D', h'⟩ := S.ex p x mx
  rw [dist_eq_norm, S.psum_eq mx h', S.psum_eq hy h]
  refine (hx D' h').trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

theorem count_le {p : X} {y : A.E} {D : Sheets A.E} (h : S.At p y D) : D.k ≤ N := by
  rw [← S.card h]
  calc D.k = ∑ _l : Fin D.k, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun l _ => S.pos h l

variable [Nontrivial A.E]

/-- A good neighbourhood of a point. -/
theorem good_ball {p : X} {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) {D : Sheets A.E} (h : S.At p y D) (P : A.E → Prop)
    (hP : ∀ᶠ x in 𝓝 y, P x) : ∃ r > 0, ∀ x ∈ ball y r, x ∈ ball (0 : A.E) (A.r p) ∧ (∀ D', S.At p x D' → Finer D x D' 1) ∧ P x := by
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff_ball.mp
    ((show ∀ᶠ x in 𝓝 y, x ∈ ball (0 : A.E) (A.r p) from isOpen_ball.mem_nhds hy).and ((S.refine hy h 1 one_pos).and hP))
  exact ⟨r, r0, hr⟩

/-- **The power sums are holomorphic on the whole chart.** -/
theorem psum_smooth {p : X} (k : ℕ) (v : A.E) {y : A.E} (hy : y ∈ ball (0 : A.E) (A.r p)) : ContDiffAt ℂ ∞ (S.psum p k v) y := by
  have main (d : ℕ) : ∀ y ∈ ball (0 : A.E) (A.r p), ∀ D, S.At p y D → N < D.k+d → ContDiffAt ℂ ∞ (S.psum p k v) y := by
    induction d with
    | zero => intro y _ D h lt; exact absurd (S.count_le h) (not_le.mpr lt)
    | succ d ih =>
      intro y hy D h lt
      obtain ⟨r, r0, hr⟩ := S.good_ball hy h _ (D.psum_smooth (S.smooth h) (fun l => S.pluri hy h l))
      have R := rado (f := fun x => S.psum p k v x-D.psum k v x) (O := ball y r) isOpen_ball
        (fun x hx => ((S.psum_continuous (hr x hx).1 k v).sub ((hr x hx).2.2 k v).continuousAt).continuousWithinAt)
        (fun x hx ne => by
          obtain ⟨D', h'⟩ := S.ex p x (hr x hx).1
          have f := ((hr x hx).2.1 D' h').same (S.pos h)
          refine (ih x (hr x hx).1 D' h' ?_).sub ((hr x hx).2.2 k v)
          rcases f.1.eq_or_lt with e | l
          · refine absurd ?_ ne
            rw [S.psum_eq (hr x hx).1 h', (f.2 e.symm).self_of_nhds.2 k v, sub_self]
          · omega) (mem_ball_self r0)
      have := R.add ((hr y (mem_ball_self r0)).2.2 k v)
      simpa only [sub_add_cancel] using this
  obtain ⟨D, h⟩ := S.ex p y hy
  exact main (N+1) y hy D h (by omega)

/-- At a stable point the weights near it are those of its sheets. -/
def Stable (p : X) (y : A.E) : Prop := ∃ D, S.At p y D ∧ ∀ᶠ x in 𝓝 y, ∀ D', S.At p x D' → ∀ l', ∃ l, D'.wt l' x = D.wt l x

/-- **The set of unstable points is small.** -/
theorem unstable_small (p : X) : Small {y | y ∈ ball (0 : A.E) (A.r p) ∧ ¬ S.Stable p y} := by
  let T (j : ℕ) : Set A.E := {y | y ∈ ball (0 : A.E) (A.r p) ∧ ¬ S.Stable p y ∧ ∃ D, S.At p y D ∧ D.k = j}
  suffices ∀ j, Small (T j) from (Small.iUnion this).mono fun y hy => by
    obtain ⟨D, h⟩ := S.ex p y hy.1
    exact Set.mem_iUnion.mpr ⟨D.k, hy.1, hy.2, D, h, rfl⟩
  refine fun j => Small.of_local fun y hy => ?_
  obtain ⟨hy, ns, D, h, rfl⟩ := hy
  obtain ⟨r, r0, hr⟩ := S.good_ball hy h _ (D.psum_smooth (S.smooth h) fun l => S.pluri hy h l)
  let f (k : ℕ) (v x : A.E) : ℂ := S.psum p k v x-D.psum k v x
  have sf (k v) : ∀ x ∈ ball y r, ContDiffAt ℂ ∞ (f k v) x := fun x hx =>
    (S.psum_smooth k v (hr x hx).1).sub ((hr x hx).2.2 k v)
  by_cases all : ∀ k v, ∀ x ∈ ball y r, f k v x = 0
  · refine absurd ⟨D, h, ?_⟩ ns
    filter_upwards [ball_mem_nhds y r0] with x hx D' h' a
    obtain ⟨l, hl⟩ := forms_same (W := fun l => hol (D.wt l x)) (W' := fun l => hol (D'.wt l x)) (S.pos h') (m := D.m)
      (fun k v => by
        have := sub_eq_zero.mp (all k v x hx)
        rw [S.psum_eq (hr x hx).1 h'] at this
        exact this) a
    exact ⟨l, hol_injective hl⟩
  · push Not at all
    obtain ⟨k, v, z, hz, nz⟩ := all
    refine ⟨ball y r, ball_mem_nhds y r0, (zeros_small isOpen_ball (sf k v)).mono fun x hx => ⟨hx.2, ?_, fun loc => ?_⟩⟩
    · obtain ⟨-, -, D', h', e⟩ := hx.1
      have g := (((hr x hx.2).2.1 D' h').same (S.pos h)).2 e
      change S.psum p k v x-_ = 0
      rw [S.psum_eq (hr x hx.2).1 h', g.self_of_nhds.2 k v, sub_self]
    · exact nz (zero_spread isOpen_ball (convex_ball y r).isPreconnected (sf k v) hx.2 loc z hz)
end SheetMap
end HarmonicMaps
