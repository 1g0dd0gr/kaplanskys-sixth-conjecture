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

public import LeanK6.TensorNorms.Filtrations.NormVolume

public section

/-!
# The diagonal and the norm of a coevaluation insertion (Section 6.2)
-/

noncomputable section
namespace LeanK6.Flag

open Module LeanK6.Orthogonal

/-- The norm on a direct sum is the minimum of the two values. -/
theorem prod_norm {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {w : AddValuation K (WithTop ℝ)}
    {s : A → WithTop ℝ} {t : B → WithTop ℝ}
    (hs : IsNorm w s) (ht : IsNorm w t) :
    IsNorm w (fun z : A × B => min (s z.1) (t z.2)) where
  top z := by
    rw [min_eq_top, hs.top, ht.top]
    rw [Prod.ext_iff (y := (0 : A × B))]
    rfl
  smul k z := by
    rw [Prod.smul_fst, Prod.smul_snd, hs.smul, ht.smul, min_add_add_left]
  add x y := by
    apply le_min
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (hs.add _ _)
    · exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (ht.add _ _)

section Diagonal
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {a b g : V → WithTop ℝ}

/-- Restricting the norm on a direct sum to its diagonal. -/
theorem min_norm (ha : IsNorm w a) (hb : IsNorm w b) :
    IsNorm w (fun x => min (a x) (b x)) :=
  (prod_norm ha hb).pullback (LinearMap.id.prod LinearMap.id)
    (fun _ _ h => congrArg Prod.fst h)

private theorem prod_quotient_snd (ha : IsNorm w a) (b : V → WithTop ℝ) :
    IsQuotient (LinearMap.snd K V V) (fun z => min (a z.1) (b z.2)) b := by
  intro y
  refine ⟨?_, (0, y), rfl, ?_⟩
  · intro x hx
    rw [← hx]
    exact min_le_right _ _
  · simp only [ha.zero, min_eq_right le_top]

private theorem prod_quotient_sub (hg : IsNorm w g) :
    IsQuotient (LinearMap.fst K V V - LinearMap.snd K V V)
      (fun z => min (g z.1) (g z.2)) g := by
  intro y
  refine ⟨?_, (y, 0), ?_, ?_⟩
  · intro x hx
    rw [← hx]
    exact hg.sub _ _
  · exact sub_zero y
  · simp only [hg.zero, min_eq_left le_top]

variable [FiniteDimensional K V]
variable (balls : ScalarBalls w) (full : Function.Surjective w)
include balls full

/-- For the two norms a and b below g, pass from the two coordinate
summands to the exact sequence with diagonal kernel and quotient x − y.
The norm on the kernel is min(a,b) and the quotient norm is at most g. -/
theorem volume_min (ha : IsNorm w a) (hb : IsNorm w b) (hg : IsNorm w g)
    (h₁ : ∀ x, a x ≤ g x) (h₂ : ∀ x, b x ≤ g x) :
    volume w a - volume w (fun x => min (a x) (b x)) ≤ volume w g - volume w b := by
  let i : V →ₗ[K] V × V := LinearMap.inl K V V
  let δ : V →ₗ[K] V × V := LinearMap.id.prod LinearMap.id
  let π : V × V →ₗ[K] V := LinearMap.fst K V V - LinearMap.snd K V V
  have hi : Function.Injective i := fun _ _ h => congrArg Prod.fst h
  have hδ : Function.Injective δ := fun _ _ h => congrArg Prod.fst h
  have hs : LinearMap.range i = LinearMap.ker (LinearMap.snd K V V) := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro h
      exact ⟨x.1, Prod.ext rfl h.symm⟩
  have hd : LinearMap.range δ = LinearMap.ker π := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      exact sub_self v
    · intro h
      change x.1 - x.2 = 0 at h
      exact ⟨x.1, Prod.ext rfl (sub_eq_zero.mp h)⟩
  have hπ : Function.Surjective π := fun x => ⟨(x,0), sub_zero x⟩
  have hS := prod_norm ha hb
  have hG := prod_norm hg hg
  obtain ⟨q, hq, hπq⟩ := hS.quotient balls full π hπ
  have hπg := prod_quotient_sub hg
  have hle := quotient_mono hπg hπq (fun x => min_le_min (h₁ _) (h₂ _))
  have hqg := volume_mono balls full hg hq hle
  have e₁ := volume_exact_of_injection balls full hS hG hb hg
    (prod_quotient_snd ha b) (prod_quotient_snd hg g) i hi hs
  have e₂ := volume_exact_of_injection balls full hS hG hq hg hπq hπg δ hδ hd
  change _ = (volume w (fun x => min (a x) (b 0)) -
    volume w (fun x => min (g x) (g 0))) + _ at e₁
  change _ = (volume w (fun x => min (a x) (b x)) -
    volume w (fun x => min (g x) (g x))) + _ at e₂
  simp only [hb.zero, hg.zero, min_eq_left le_top] at e₁
  simp only [min_self] at e₂
  linarith only [e₁, e₂, hqg]

end Diagonal

section Insertion

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K Z]
variable {w : AddValuation K (WithTop ℝ)} (balls : ScalarBalls w) (full : Function.Surjective w)
include balls full

/-- The loss after one insertion, pushed to the fixed exterior quotient.
First use the decomposition of each inserted vector to bound the
contraction quotient. Apply the diagonal estimate on the source, then
monotonicity of determinant differences under restriction. -/
theorem volume_insert {A B' D' : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B'] [Module K B'] [AddCommGroup D'] [Module K D']
    (upper lower : V → WithTop ℝ) (hu : IsNorm w upper) (hl : IsNorm w lower)
    (i : W →ₗ[K] V) (hi : Function.Injective i)
    (f : D' →ₗ[K] W) (R : W →ₗ[K] Z)
    (a : W → WithTop ℝ) (b : D' → WithTop ℝ)
    (hn : IsNorm w a) (ha : ∀ x, a x ≤ upper (i x))
    (join : (A × B') →ₗ[K] V) (sA : A → WithTop ℝ) (sB : B' → WithTop ℝ)
    (hlow : IsQuotient join (fun z => min (sA z.1) (sB z.2)) lower)
    (hadd : ∀ z, min (sA z.1) (sB z.2) ≤ upper (join z))
    (decompose : ∀ x z, join z = i x → ∃ y, f y = x ∧ sB z.2 ≤ b y)
    {a' b' : Z → WithTop ℝ} (hna : IsNorm w a') (hnb : IsNorm w b')
    (hra : IsQuotient R a a') (hrb : IsQuotient (R.comp f) b b') :
    volume w a' - volume w b' ≤ volume w upper - volume w lower := by
  have h : ∀ x, lower x ≤ upper x := by
    intro x
    obtain ⟨z,rfl,hz⟩ := (hlow x).2
    exact hz.symm.le.trans (hadd z)
  have hb (x : W) : lower (i x) ≤ b' (R x) := by
    obtain ⟨z,hz,he⟩ := (hlow (i x)).2
    obtain ⟨y,hy,hby⟩ := decompose x z hz
    apply he.symm.le.trans
    apply (min_le_right _ _).trans
    apply hby.trans
    rw [← hy]
    exact hrb.le y
  let m := fun x => min (a x) (lower (i x))
  have hm : IsNorm w m := min_norm hn (hl.pullback i hi)
  obtain ⟨q,hq,hR⟩ := hm.quotient balls full R hra.surjective
  have hqb (z : Z) : q z ≤ b' z := by
    obtain ⟨x,rfl,hx⟩ := (hR z).2
    exact hx.symm.le.trans ((min_le_right _ _).trans (hb x))
  calc
    _ ≤ volume w a' - volume w q :=
      sub_le_sub_left (volume_mono balls full hnb hq hqb) _
    _ ≤ volume w a - volume w m :=
      volume_push balls full hn hm hna hq hra hR (fun _ => min_le_left _ _)
    _ ≤ volume w (upper ∘ i) - volume w (lower ∘ i) :=
      volume_min balls full hn (hl.pullback i hi) (hu.pullback i hi) ha (fun x => h (i x))
    _ ≤ _ := volume_pull balls full hu hl h i hi

end Insertion

end LeanK6.Flag
