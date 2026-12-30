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

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Orthogonal projection and quotient norms over a spherically complete field

For a finite-dimensional vector space, assume spherical completeness on
scalar balls indexed by coordinate spaces and surjectivity of the additive
valuation onto the extended real values. Both hold for the field of §5.

The normalized error of best approximation extends an orthogonal frame.
Maximizing the length while retaining the initial coordinate slots gives
a contractive linear projection onto any subspace. Correcting a splitting
then gives simultaneous linear lifts attaining the quotient maxima.
-/

noncomputable section
namespace LeanK6.Orthogonal
open Module

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ}

/-- Additive norms. Higher values mean shorter vectors. -/
structure IsNorm (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) : Prop where
  top : ∀ x, s x = ⊤ ↔ x = 0
  smul : ∀ (a : K) x, s (a • x) = w a + s x
  add : ∀ x y, min (s x) (s y) ≤ s (x + y)

theorem IsNorm.zero (h : IsNorm w s) : s 0 = ⊤ := (h.top _).mpr rfl

theorem IsNorm.neg (h : IsNorm w s) (x : V) : s (-x) = s x := by
  rw [← neg_one_smul K x, h.smul, w.map_neg, w.map_one, zero_add]

theorem IsNorm.sub (h : IsNorm w s) (x y : V) : min (s x) (s y) ≤ s (x-y) := by
  simpa only [h.neg, sub_eq_add_neg] using h.add x (-y)

theorem IsNorm.restrict (h : IsNorm w s) (P : Submodule K V) :
    IsNorm w (fun x : P => s x) where
  top x := (h.top _).trans ⟨fun hx => Subtype.ext hx, fun hx => by rw [hx]; rfl⟩
  smul a x := h.smul a x
  add x y := h.add x y

/-- Only balls in the scalar field indexed by a coordinate space are
needed. This is implied by spherical completeness in any universe. -/
def ScalarBalls (w : AddValuation K (WithTop ℝ)) : Prop :=
  ∀ {n : ℕ} (x : (Fin n → K) → K) (t : (Fin n → K) → WithTop ℝ),
    (∀ i j, min (t i) (t j) ≤ w (x i - x j)) → ∃ y : K, ∀ i, t i ≤ w (y - x i)

/-- Thresholds give the coordinate minimum without a nonempty-dimension
hypothesis: for an empty tuple the minimum is +∞. -/
def Frame (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ)
    {n : ℕ} (g : (Fin n → K) →ₗ[K] V) : Prop :=
  ∀ c t, t ≤ s (g c) ↔ ∀ i, t ≤ w (c i)

variable {m n : ℕ} {g : (Fin n → K) →ₗ[K] V}

theorem Frame.coord (a : Frame w s g) (c : Fin n → K) (i : Fin n) : s (g c) ≤ w (c i) :=
  (a c _).mp le_rfl i

theorem Frame.injective (a : Frame w s g) (h : IsNorm w s) : Function.Injective g := by
  intro c d hcd
  ext i
  by_contra hc
  apply w.ne_top_iff.mpr (sub_ne_zero.mpr hc)
  have hi := a.coord (c-d) i
  rw [map_sub, hcd, sub_self, h.zero, top_le_iff] at hi
  exact hi

theorem Frame.dim [FiniteDimensional K V] (a : Frame w s g) (h : IsNorm w s) :
    n ≤ finrank K V := by
  simpa only [finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (a.injective h)

/-- A best approximation to any vector in the range metric. The scalar
balls for each coordinate use *all* candidate approximations. -/
theorem Frame.best (a : Frame w s g) (h : IsNorm w s) (B : ScalarBalls w) (x : V) :
    ∃ b, ∀ c, s (x - g c) ≤ s (x - g b) := by
  let t (c : Fin n → K) := s (x - g c)
  have hpair (i : Fin n) (c d : Fin n → K) : min (t c) (t d) ≤ w (c i - d i) := by
    have hi := h.sub (x - g d) (x - g c)
    rw [sub_sub_sub_cancel_left, min_comm, ← map_sub] at hi
    exact hi.trans (a.coord (c-d) i)
  choose b hb using fun i => B (fun c => c i) t (hpair i)
  refine ⟨b, fun c => ?_⟩
  have hbc : t c ≤ s (g b - g c) := by
    rw [← map_sub]
    exact (a _ _).mpr fun i => hb i c
  have ht := (le_min (le_refl (s (x - g c))) hbc).trans (h.sub (x - g c) (g b - g c))
  rwa [sub_sub_sub_cancel_right] at ht

/-- With a new leading vector, the old coordinates form the tail. -/
def prepend (z : V) (g : (Fin n → K) →ₗ[K] V) : (Fin (n+1) → K) →ₗ[K] V where
  toFun c := c 0 • z + g (fun i => c i.succ)
  map_add' c d := by
    change (c 0 + d 0) • z + g ((fun i => c i.succ) + (fun i => d i.succ)) = _
    rw [add_smul, map_add, add_add_add_comm]
  map_smul' a c := by
    change (a * c 0) • z + g (a • (fun i => c i.succ)) = a • (c 0 • z + g _)
    rw [mul_smul, map_smul, smul_add]

theorem prepend_apply (z : V) (c : Fin (n+1) → K) :
    prepend z g c = c 0 • z + g (fun i => c i.succ) := rfl

/-- The scalar ball theorem supplies a best vector whose normalized error extends the frame. -/
theorem Frame.enlarge (a : Frame w s g) (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (hg : ¬Function.Surjective g) :
    ∃ z : V, Frame w s (prepend z g) := by
  obtain ⟨x,hx⟩ := not_forall.mp hg
  obtain ⟨b,hb⟩ := a.best h B x
  have hne : s (x - g b) ≠ ⊤ :=
    fun he => hx ⟨b,(sub_eq_zero.mp ((h.top _).mp he)).symm⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨u,hu⟩ := hw ((-t : ℝ) : WithTop ℝ)
  have hnu : u ≠ 0 := w.ne_top_iff.mp (hu.symm ▸ WithTop.coe_ne_top)
  let z := u • (x - g b)
  have hz : s z = 0 := by
    rw [show z = _ from rfl, h.smul, hu, ← ht, ← WithTop.coe_add, neg_add_cancel,
      WithTop.coe_zero]
  have hq (q : K) (c : Fin n → K) : s (q • z + g c) ≤ w q := by
    by_cases h0 : q = 0
    · rw [h0, w.map_zero]; exact le_top
    have hqu := mul_ne_zero h0 hnu
    let d := b - (q*u)⁻¹ • c
    have hrep : q • z + g c = (q*u) • (x - g d) := by
      dsimp only [z,d]
      rw [← mul_smul, map_sub, map_smul, sub_sub_eq_add_sub,
        ← sub_add_eq_add_sub, smul_add, smul_inv_smul₀ hqu]
    calc
      _ = w (q*u) + s (x - g d) := by rw [hrep, h.smul]
      _ ≤ w (q*u) + s (x - g b) := add_le_add_right (hb d) _
      _ = s (q • z) := by dsimp only [z]; rw [← mul_smul, h.smul]
      _ = w q := by rw [h.smul, hz, add_zero]
  refine ⟨z, fun c r => ?_⟩
  let d := fun i : Fin n => c i.succ
  rw [Fin.forall_fin_succ, prepend_apply]
  change r ≤ s (c 0 • z + g d) ↔ r ≤ w (c 0) ∧ ∀ i, r ≤ w (d i)
  rw [← a d r]
  constructor
  · intro hr
    have h0 := hr.trans (hq (c 0) d)
    refine ⟨h0,?_⟩
    have hz' : r ≤ s (c 0 • z) := by rw [h.smul, hz, add_zero]; exact h0
    simpa only [add_sub_cancel_left] using
      (le_min hr hz').trans (h.sub (c 0 • z + g d) (c 0 • z))
  · rintro ⟨hr,hd⟩
    apply le_trans _ (h.add _ _)
    rwa [h.smul, hz, add_zero, le_min_iff, and_iff_left hd]

/-- Preserve the given frame on coordinate slots identified by an
embedding. Keeping these slots gives a contractive projection. -/
theorem Frame.complete [FiniteDimensional K V] {g₀ : (Fin m → K) →ₗ[K] V}
    (a₀ : Frame w s g₀) (h : IsNorm w s) (B : ScalarBalls w) (hw : Function.Surjective w) :
    ∃ n, ∃ e : (Fin n → K) ≃ₗ[K] V, Frame w s e.toLinearMap ∧
      ∃ f : Fin m ↪ Fin n, ∀ c, (∀ i, e.symm (g₀ c) (f i) = c i) ∧
        (∀ j, j ∉ Set.range f → e.symm (g₀ c) j = 0) := by
  classical
  let P (n : ℕ) := ∃ g : (Fin n → K) →ₗ[K] V, Frame w s g ∧
    ∃ f : Fin m ↪ Fin n, ∀ c, ∃ d, g d = g₀ c ∧ (∀ i, d (f i) = c i) ∧
      (∀ j, j ∉ Set.range f → d j = 0)
  have h₀ : P m := by
    refine ⟨g₀,a₀,.refl _, fun c => ⟨c,rfl,fun _ => rfl,fun j hj => ?_⟩⟩
    exact (hj ⟨j,rfl⟩).elim
  let n := Nat.findGreatest P (finrank K V)
  obtain ⟨g, a, f, hf⟩ := show P n from Nat.findGreatest_spec (a₀.dim h) h₀
  have hg : Function.Surjective g := by
    by_contra hng
    obtain ⟨z,az⟩ := a.enlarge h B hw hng
    apply Nat.findGreatest_is_greatest (Nat.lt_succ_self n) (az.dim h)
    refine ⟨prepend z g,az,f.trans (Fin.succEmb n),fun c => ?_⟩
    obtain ⟨d,hd,hi,hj⟩ := hf c
    refine ⟨Fin.cons (α := fun _ => K) 0 d, ?_,?_,?_⟩
    · simpa only [prepend_apply,Fin.cons_zero,Fin.cons_succ,zero_smul,zero_add] using hd
    · intro i
      change (Fin.cons (α := fun _ => K) 0 d) (f i).succ = c i
      rw [Fin.cons_succ,hi]
    · intro j
      cases j using Fin.cases with
      | zero => intro; exact Fin.cons_zero _ _
      | succ j =>
        intro hj'
        rw [Fin.cons_succ]
        apply hj
        rintro ⟨i,rfl⟩
        exact hj' ⟨i,rfl⟩
  let e := LinearEquiv.ofBijective g ⟨a.injective h,hg⟩
  refine ⟨n,e,a,f,fun c => ?_⟩
  obtain ⟨d,hd,hi,hj⟩ := hf c
  change e d = g₀ c at hd
  rw [← hd,e.symm_apply_apply]
  exact ⟨hi,hj⟩

/-- Existence of orthonormal coordinates, including the zero space. -/
theorem IsNorm.equiv [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) :
    ∃ n, ∃ e : (Fin n → K) ≃ₗ[K] V, Frame w s e.toLinearMap := by
  have a : Frame w s (0 : (Fin 0 → K) →ₗ[K] V) := by
    intro c t
    simp [h.zero]
  obtain ⟨n,e,he,_⟩ := a.complete h B hw
  exact ⟨n,e,he⟩

/-- In the usual Mathlib coordinates. -/
def IsONB (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) {ι : Type*}
    (b : Basis ι K V) : Prop :=
  ∀ x t, t ≤ s x ↔ ∀ j, t ≤ w (b.repr x j)

theorem IsNorm.basis [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) :
    ∃ b : Basis (Fin (finrank K V)) K V, IsONB w s b := by
  obtain ⟨n,e,he⟩ := h.equiv B hw
  have hdim : n = finrank K V := by simpa only [finrank_pi, Fintype.card_fin] using e.finrank_eq
  subst n
  refine ⟨Basis.ofEquivFun e.symm,fun x t => ?_⟩
  simpa only [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
    Basis.ofEquivFun_repr_apply] using he (e.symm x) t

/-- Coordinate projection in an extended orthonormal frame. -/
theorem IsNorm.projection [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (P : Submodule K V) :
    ∃ r : V →ₗ[K] P, (∀ y : P, r y = y) ∧ ∀ x, s x ≤ s (r x : V) := by
  obtain ⟨m,e,he⟩ := (h.restrict P).equiv B hw
  let g : (Fin m → K) →ₗ[K] V := P.subtype.comp e.toLinearMap
  obtain ⟨n,E,hE,f,hf⟩ := Frame.complete (g₀ := g) he h B hw
  let keep : (Fin n → K) →ₗ[K] (Fin m → K) := LinearMap.pi fun i => LinearMap.proj (f i)
  let r := e.toLinearMap.comp (keep.comp E.symm.toLinearMap)
  refine ⟨r, fun y => ?_, fun x => ?_⟩
  · have hp : keep (E.symm (y : V)) = e.symm y := by
      ext i
      have hi := (hf (e.symm y)).1 i
      have hgy : g (e.symm y) = (y : V) := congrArg Subtype.val (e.apply_symm_apply y)
      rw [hgy] at hi
      exact hi
    change e (keep (E.symm (y : V))) = y
    rw [hp,e.apply_symm_apply]
  · apply (he (keep (E.symm x)) (s x)).mpr
    intro i
    have hi := hE.coord (E.symm x) (f i)
    rw [LinearEquiv.coe_toLinearMap, E.apply_symm_apply] at hi
    exact hi

/-- A contractive projection supplies a best approximation, simultaneously
for every coset. -/
theorem IsNorm.best_projection (h : IsNorm w s) {P : Submodule K V} {r : V →ₗ[K] P}
    (hr : ∀ y : P, r y = y) (hc : ∀ x, s x ≤ s (r x : V)) (x : V) (y : P) :
    s (x - (y : V)) ≤ s (x - (r x : V)) := by
  have hx : s (x - (y : V)) ≤ s (x - (y : V) - (r (x - (y : V)) : V)) :=
    (le_min le_rfl (hc _)).trans (h.sub _ _)
  rwa [map_sub,hr,Submodule.coe_sub,sub_sub_sub_cancel_right] at hx

variable {W : Type*} [AddCommGroup W] [Module K W]

theorem IsNorm.pullback (h : IsNorm w s) (u : W →ₗ[K] V) (hu : Function.Injective u) :
    IsNorm w (s ∘ u) where
  top x := by simp only [Function.comp_apply,h.top,map_eq_zero_iff _ hu]
  smul a x := by simp only [Function.comp_apply,map_smul,h.smul]
  add x y := by simpa only [Function.comp_apply,map_add] using h.add (u x) (u y)

/-- The defining maximum of the additive quotient norm, with attainment. -/
def IsQuotient (p : V →ₗ[K] W) (s : V → WithTop ℝ) (q : W → WithTop ℝ) : Prop :=
  ∀ y, (∀ x, p x = y → s x ≤ q y) ∧ ∃ x, p x = y ∧ s x = q y

variable {q : W → WithTop ℝ} {p : V →ₗ[K] W}

theorem IsQuotient.le (hq : IsQuotient p s q) (x : V) : s x ≤ q (p x) :=
  (hq _).1 x rfl

theorem IsQuotient.surjective (hq : IsQuotient p s q) : Function.Surjective p := by
  intro y
  obtain ⟨x,hx,_⟩ := (hq y).2
  exact ⟨x,hx⟩

theorem IsQuotient.unique (h : IsQuotient p s q) {q' : W → WithTop ℝ}
    (h' : IsQuotient p s q') : q = q' := by
  ext y
  obtain ⟨x,hx,he⟩ := (h y).2
  obtain ⟨x',hx',he'⟩ := (h' y).2
  exact le_antisymm (he ▸ (h' y).1 x hx) (he' ▸ (h y).1 x' hx')

/-- Correct any linear splitting by the contractive projection onto the
kernel. This realizes all fibre maxima by one linear map. -/
theorem IsNorm.quotient_section [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) :
    ∃ g : W →ₗ[K] V, (∀ y, p (g y) = y) ∧ IsQuotient p s (s ∘ g) := by
  obtain ⟨r,hr,hc⟩ := h.projection B hw (LinearMap.ker p)
  obtain ⟨u,hu⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hu' (y : W) : p (u y) = y := LinearMap.congr_fun hu y
  let g := u - (LinearMap.ker p).subtype.comp (r.comp u)
  have hg (y : W) : p (g y) = y := by
    change p (u y - (r (u y) : V)) = y
    rw [map_sub, hu', LinearMap.mem_ker.mp (r (u y)).property, sub_zero]
  refine ⟨g,hg,fun y => ⟨fun x hx => ?_,⟨g y,hg y,rfl⟩⟩⟩
  let z : LinearMap.ker p :=
    ⟨u y-x, LinearMap.mem_ker.mpr (by rw [map_sub, hu', hx, sub_self])⟩
  have hz := h.best_projection hr hc (u y) z
  change s (u y - (u y - x)) ≤ s (g y) at hz
  rwa [sub_sub_cancel] at hz

theorem IsNorm.quotient [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (p : V →ₗ[K] W)
    (hp : Function.Surjective p) :
    ∃ q, IsNorm w q ∧ IsQuotient p s q := by
  obtain ⟨g,hg,hq⟩ := h.quotient_section B hw p hp
  exact ⟨_,h.pullback g (Function.LeftInverse.injective (g := p) hg),hq⟩

theorem IsNorm.splitting [FiniteDimensional K V] (h : IsNorm w s)
    (B : ScalarBalls w) (hw : Function.Surjective w) (p : V →ₗ[K] W)
    (hq : IsQuotient p s q) :
    ∃ g : W →ₗ[K] V, (∀ y, p (g y) = y) ∧ ∀ y, s (g y) = q y := by
  obtain ⟨g,hg,hq'⟩ := h.quotient_section B hw p hq.surjective
  exact ⟨g,hg,congrFun (hq'.unique hq)⟩

/-- Every isometric section makes the decomposition orthogonal. -/
theorem IsQuotient.orthogonal (hq : IsQuotient p s q) (h : IsNorm w s)
    {g : W →ₗ[K] V} (hg : ∀ y, p (g y) = y) (hs : ∀ y, s (g y) = q y)
    (x : LinearMap.ker p) (y : W) :
    s ((x : V) + g y) = min (s (x : V)) (q y) := by
  have hy := hq.le ((x : V) + g y)
  rw [map_add,LinearMap.mem_ker.mp x.property,hg,zero_add] at hy
  apply le_antisymm _ (by rw [← hs]; exact h.add _ _)
  refine le_min ?_ hy
  have hgy : s ((x : V) + g y) ≤ s (g y) := by rwa [hs]
  simpa only [add_sub_cancel_right] using
    (le_min le_rfl hgy).trans (h.sub ((x : V) + g y) (g y))

end LeanK6.Orthogonal
