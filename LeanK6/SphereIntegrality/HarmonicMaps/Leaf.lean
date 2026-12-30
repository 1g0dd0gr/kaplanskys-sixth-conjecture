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

public import LeanK6.SphereIntegrality.HarmonicMaps.Gram
public import LeanK6.SphereIntegrality.HarmonicMaps.Sheet
public import LeanK6.Rigidity.HarmonicForms.Siu
public import LeanK6.Rigidity.HarmonicForms.Stokes

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The cutoff energy and the cutoff current of sheets

`enr` is the cutoff energy of the weights of the sheets at a point, and `cur` is
the one-form in the divergence identity with the cutoff. Near a point both can be
computed with the sheets of this point (`near_same`), so they are smooth. -/
noncomputable section
namespace HarmonicMaps
open Finset Filter Topology Module Metric Coincide
open LeanK6.PeriodMaps.Harmonic.Elliptic
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Label
variable {N k k' : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Each label `l` is used `m l` times. -/
def Lab (m : Fin k → ℕ) (f : Fin N → Fin k) : Prop := ∀ l, (univ.filter fun i => f i = l).card = m l

theorem exists_lab {m : Fin k → ℕ} (h : ∑ l, m l = N) : ∃ f : Fin N → Fin k, Lab m f := by
  have e : Fintype.card (Σ l, Fin (m l)) = Fintype.card (Fin N) := by simp [h]
  let π := Fintype.equivOfCardEq e
  refine ⟨fun i => (π.symm i).1,fun l => ?_⟩
  rw [card_filter,← Equiv.sum_comp π,Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply]
  rw [sum_eq_single l (fun a _ h => by simp [h]) (by simp)]
  simp

theorem lab_perm {m : Fin k → ℕ} {f f' : Fin N → Fin k} (h : Lab m f) (h' : Lab m f') : ∃ π : Fin N ≃ Fin N, ∀ i, f' i = f (π i) := by
  let e : ∀ l, {i // f' i = l} ≃ {i // f i = l} := fun l =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype,h l,h' l])
  refine ⟨Equiv.ofFiberEquiv (f := f') (g := f) e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- A labelling by indices with the same classes. -/
def repr (f : Fin N → Fin k) (i : Fin N) : Fin N := (univ.filter fun j => f j = f i).min' ⟨i,by simp⟩
theorem repr_eq (f : Fin N → Fin k) (i j : Fin N) : repr f i = repr f j ↔ f i = f j := by
  have s : ∀ i, f (repr f i) = f i := fun i => (mem_filter.mp (min'_mem (univ.filter fun j => f j = f i) ⟨i,by simp⟩)).2
  refine ⟨fun h => by rw [← s i,h,s j],fun h => ?_⟩
  simp only [repr,h]

/-- The average of a family over the labels of a refinement. -/
theorem avg_lab {m : Fin k → ℕ} {m' : Fin k' → ℕ} {g : Fin k' → Fin k} {f : Fin N → Fin k'} (hf : Lab m' f) (pos : ∀ l, 0 < m l)
    (hm : ∀ l, m l = ∑ l' ∈ univ.filter fun l' => g l' = l, m' l') {φ : Fin k → V} {φ' : Fin k' → V}
    (h : ∀ l, (m l : ℝ)•φ l = ∑ l' ∈ univ.filter fun l' => g l' = l, (m' l' : ℝ)•φ' l') :
    Lab m (fun i => g (f i)) ∧ avg (repr fun i => g (f i)) (fun i => φ' (f i)) = fun i => φ (g (f i)) := by
  have su : ∀ {M : Type} [AddCommMonoid M] (F : Fin k' → M) l, ∑ i ∈ univ.filter fun i => g (f i) = l, F (f i) =
      ∑ l' ∈ univ.filter fun l' => g l' = l, m' l'•F l' := fun F l => by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun i => g (f i) = l) (t := univ.filter fun l' => g l' = l) (g := f)
      (fun i hi => by simpa using hi)]
    refine sum_congr rfl fun l' hl' => ?_
    rw [filter_filter,sum_congr rfl (g := fun _ => F l') fun i hi => by rw [(mem_filter.mp hi).2.2],sum_const,← hf l']
    congr 2
    refine filter_congr fun i _ => ⟨fun h => h.2,fun h => ⟨by rw [h]; exact (mem_filter.mp hl').2,h⟩⟩
  have L : Lab m (fun i => g (f i)) := fun l => by
    rw [hm,card_eq_sum_ones,su (fun _ => 1)]; simp
  refine ⟨L,funext fun i => ?_⟩
  rw [avg_apply]
  have e : (univ.filter fun j => repr (fun i => g (f i)) j = repr (fun i => g (f i)) i) = univ.filter fun j => g (f j) = g (f i) :=
    filter_congr fun j _ => repr_eq _ _ _
  rw [e,L,su]
  have := h (g (f i))
  simp only [Nat.cast_smul_eq_nsmul] at this ⊢
  rw [← this,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pos _).ne'),one_smul]
end Label

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : ℕ}

/-- Multiplication by the imaginary unit as a continuous map. -/
def rotL (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (turn E)
/-- The part of type (1,1) of a second derivative. -/
def levi (f : E → ℝ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ := hess f y+(hess f y).bilinearComp (rotL E) (rotL E)
theorem levi_apply (f : E → ℝ) (y v w : E) : levi f y v w = hess f y v w+hess f y (Complex.I•v) (Complex.I•w) := rfl

namespace Sheets
variable (D : Sheets E) (f : Fin N → Fin D.k) (δ : ℝ) (b : E →L[ℝ] E) (y : E)

/-- The list of the gradients of the weights. -/
def low (i : Fin N) : E := sharp E (D.wt (f i) y)

/-- The part of type (1,1) of the second derivative of a weight. -/
def two (l : Fin D.k) : E →L[ℝ] E →L[ℝ] ℝ := (D.m l : ℝ)⁻¹•levi (D.Q l) y

/-- The matrix of the inner products for the metric. -/
def mat : Fin N → Fin N → ℝ := gram (fun i => b (D.low f y i)) (D.low f y)

/-- The cutoff energy. -/
def enr : ℝ := δ^2*gr ((δ^2)⁻¹•D.mat f b y)

/-- The argument of the current. -/
def arg : E →L[ℝ] (Fin N → Fin N → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
  (D.two y (f i)).flip (b (D.low f y j))

/-- The cutoff current. -/
def cur : E →L[ℝ] ℝ := (fderiv ℝ gr ((δ^2)⁻¹•D.mat f b y)).comp (D.arg f b y)

theorem arg_gram (v : E) : D.arg f b y v = gram (fun i => sharp E (D.two y (f i) v)) (fun j => b (D.low f y j)) := by
  funext i j
  change D.two y (f i) v (b (D.low f y j)) = _
  rw [gram,sharp_inner]

theorem gr_perm_deriv (π : Fin N ≃ Fin N) (G M : Fin N → Fin N → ℝ) :
    fderiv ℝ gr (fun i j => G (π i) (π j)) (fun i j => M (π i) (π j)) = fderiv ℝ gr G M := by
  let P : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun G i j => G (π i) (π j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have e : gr ∘ P = (gr : (Fin N → Fin N → ℝ) → ℝ) := funext fun G => gr_perm π G
  have h := fderiv_comp G (gr_smooth.differentiable (by simp) (P G)) (P.differentiableAt)
  rw [e,P.fderiv] at h
  rw [h]; rfl

theorem enr_perm {f f' : Fin N → Fin D.k} (h : Lab D.m f) (h' : Lab D.m f') : D.enr f δ b y = D.enr f' δ b y ∧
    D.cur f δ b y = D.cur f' δ b y := by
  obtain ⟨π,hπ⟩ := lab_perm h h'
  have e : (δ^2)⁻¹•D.mat f' b y = fun i j => ((δ^2)⁻¹•D.mat f b y) (π i) (π j) := by
    funext i j
    change (δ^2)⁻¹*⟪b (sharp E (D.wt (f' i) y)),sharp E (D.wt (f' j) y)⟫ = _
    rw [hπ i,hπ j]; rfl
  constructor
  · rw [enr,enr,e,gr_perm]
  · ext v
    change _ = fderiv ℝ gr ((δ^2)⁻¹•D.mat f' b y) (D.arg f' b y v)
    have e' : D.arg f' b y v = fun i j => D.arg f b y v (π i) (π j) := by
      funext i j
      change D.two y (f' i) v (b (sharp E (D.wt (f' j) y))) = _
      rw [hπ i,hπ j]; rfl
    rw [e,e',gr_perm_deriv]; rfl
end Sheets
end HarmonicMaps
