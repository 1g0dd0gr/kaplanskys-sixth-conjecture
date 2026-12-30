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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Exact dual additive norms in finite dimension

Uniform shifts describe the lower bounds of the dual norm, avoiding
subtraction at +∞. In an orthonormal basis these shifts can be tested
on basis vectors. In particular the supremum of admissible shifts is
attained and, in positive dimension, is also the minimum over the unit
sphere. The contractive projection from OrthogonalProjection furnishes
one linear lifting of all covectors preserving every dual norm.
-/

noncomputable section
namespace LeanK6.Orthogonal
open Module

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ}
variable {ι : Type*} {b : Basis ι K V}

/-- Finite minimum, including the empty family. -/
theorem finite_threshold [Finite ι] (f : ι → WithTop ℝ) :
    ∃ t, ∀ u, u ≤ t ↔ ∀ i, u ≤ f i := by
  classical
  letI := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with h|h
  · exact ⟨⊤,fun _ => ⟨fun _ i => (h.false i).elim,fun _ => le_top⟩⟩
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i,fun _ => ⟨fun hu j => hu.trans (hmin j (Finset.mem_univ _)),fun hu => hu i⟩⟩

theorem value_sum {t : WithTop ℝ} {f : ι → K} {F : Finset ι}
    (hf : ∀ i ∈ F, t ≤ w (f i)) : t ≤ w (∑ i ∈ F, f i) :=
  Finset.sum_induction f (fun x => t ≤ w x)
    (fun x y hx hy => (le_min hx hy).trans (w.map_add x y))
    (by change t ≤ w 0; rw [w.map_zero]; exact le_top) hf

theorem IsNorm.sum (h : IsNorm w s) {t : WithTop ℝ} {f : ι → V} {F : Finset ι}
    (hf : ∀ i ∈ F, t ≤ s (f i)) : t ≤ s (∑ i ∈ F, f i) :=
  Finset.sum_induction f (fun x => t ≤ s x)
    (fun x y hx hy => (le_min hx hy).trans (h.add x y))
    (by change t ≤ s 0; rw [h.zero]; exact le_top) hf

/-- The norm specified by a basis, without a default index. -/
def coordNorm (w : AddValuation K (WithTop ℝ)) (b : Basis ι K V) (x : V) :=
  sSup {t | ∀ i, t ≤ w (b.repr x i)}

theorem coordinate [Finite ι] (w : AddValuation K (WithTop ℝ)) (b : Basis ι K V) :
    IsONB w (coordNorm w b) b := by
  intro x t
  obtain ⟨u,hu⟩ := finite_threshold (fun i => w (b.repr x i))
  have hmax : IsGreatest {v | ∀ i, v ≤ w (b.repr x i)} u :=
    ⟨(hu u).mp le_rfl,fun v hv => (hu v).mpr hv⟩
  rw [coordNorm,hmax.csSup_eq]
  exact hu t

theorem IsONB.unique (a : IsONB w s b) {s' : V → WithTop ℝ} (a' : IsONB w s' b) :
    s = s' := by
  ext x
  exact le_antisymm ((a' x _).mpr ((a x _).mp le_rfl)) ((a x _).mpr ((a' x _).mp le_rfl))

theorem IsONB.coord (a : IsONB w s b) (x : V) (i : ι) : s x ≤ w (b.repr x i) :=
  (a x _).mp le_rfl i

theorem IsONB.unit (a : IsONB w s b) (i : ι) : s (b i) = 0 := by
  classical
  apply le_antisymm
  · simpa only [Basis.repr_self,Finsupp.single_eq_same,w.map_one] using a.coord (b i) i
  · apply (a (b i) _).mpr
    intro j
    rw [Basis.repr_self,Finsupp.single_apply]
    split
    · rw [w.map_one]
    · rw [w.map_zero]
      exact le_top

theorem IsONB.zero (a : IsONB w s b) : s 0 = ⊤ := by
  apply top_le_iff.mp
  apply (a _ _).mpr
  intro i
  rw [map_zero,Finsupp.zero_apply,w.map_zero]

theorem IsONB.minCoord [Finite ι] [Nonempty ι] (a : IsONB w s b) (x : V) :
    ∃ i, w (b.repr x i) = s x := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => w (b.repr x j))
    Finset.univ_nonempty
  exact ⟨i,le_antisymm ((a x _).mpr (fun j => hi j (Finset.mem_univ _))) (a.coord x i)⟩

/-- Coordinate minima are nondegenerate, homogeneous and ultrametric. -/
theorem IsONB.norm [Finite ι] (a : IsONB w s b) : IsNorm w s where
  top x := by
    refine ⟨fun hx => ?_,fun hx => hx.symm ▸ a.zero⟩
    apply b.repr.map_eq_zero_iff.mp
    ext i
    by_contra hi
    apply w.ne_top_iff.mpr hi
    exact top_le_iff.mp (hx ▸ a.coord x i)
  smul q x := by
    have scale (i : ι) : w (b.repr (q • x) i) = w q + w (b.repr x i) := by
      rw [map_smul,Finsupp.smul_apply,smul_eq_mul,w.map_mul]
    apply le_antisymm
    · rcases isEmpty_or_nonempty ι with he|he
      · have hx : s x = ⊤ := top_le_iff.mp ((a x _).mpr (fun i => (he.false i).elim))
        rw [hx,WithTop.add_top]; exact le_top
      obtain ⟨i,hi⟩ := a.minCoord x
      exact (a.coord _ i).trans_eq ((scale i).trans (congrArg (w q + ·) hi))
    · apply (a _ _).mpr
      intro i
      rw [scale]
      exact add_le_add_right (a.coord x i) _
  add x y := by
    apply (a _ _).mpr
    intro i
    rw [map_add,Finsupp.add_apply]
    exact (min_le_min (a.coord x i) (a.coord y i)).trans (w.map_add _ _)

/-- Dual additive norm, expressed as a greatest uniform shift. This avoids
nonexistent differences at +∞. The lemmas below prove the defining set
is nonempty and its exact endpoint is included. -/
def dual (w : AddValuation K (WithTop ℝ)) (s : V → WithTop ℝ) (f : Dual K V) :=
  sSup {t | ∀ x, t + s x ≤ w (f x)}

theorem IsONB.bound [Finite ι] (a : IsONB w s b) (f : Dual K V) (t : WithTop ℝ) :
    (∀ x, t + s x ≤ w (f x)) ↔ ∀ i, t ≤ w (f (b i)) := by
  classical
  letI := Fintype.ofFinite ι
  refine ⟨fun h i => ?_,fun h x => ?_⟩
  · simpa only [a.unit,add_zero] using h (b i)
  · have hx := congrArg f (b.sum_repr x)
    rw [← hx, map_sum]
    apply value_sum
    intro i _
    rw [map_smul,smul_eq_mul,w.map_mul,add_comm t]
    exact add_le_add (a.coord x i) (h i)

theorem IsONB.dual_iff [Finite ι] (a : IsONB w s b) (f : Dual K V) (t : WithTop ℝ) :
    t ≤ dual w s f ↔ ∀ x, t + s x ≤ w (f x) := by
  obtain ⟨u,hu⟩ := finite_threshold (fun i => w (f (b i)))
  have hmax : IsGreatest {v | ∀ x, v + s x ≤ w (f x)} u :=
    ⟨(a.bound f u).mpr ((hu u).mp le_rfl), fun v hv => (hu v).mpr ((a.bound f v).mp hv)⟩
  rw [dual,hmax.csSup_eq,hu,a.bound]

theorem IsONB.dualBasis [Finite ι] [DecidableEq ι] (a : IsONB w s b) :
    IsONB w (dual w s) b.dualBasis := by
  intro f t
  simp only [a.dual_iff,a.bound,Basis.dualBasis_repr]

variable [FiniteDimensional K V] (h : IsNorm w s) (B : ScalarBalls w) (hw : Function.Surjective w)

include h B hw

theorem IsNorm.dual_iff (f : Dual K V) (t : WithTop ℝ) :
    t ≤ dual w s f ↔ ∀ x, t + s x ≤ w (f x) := by
  obtain ⟨b,a⟩ := h.basis B hw
  exact a.dual_iff _ _

theorem IsNorm.dual_le (f : Dual K V) (x : V) : dual w s f + s x ≤ w (f x) :=
  (h.dual_iff B hw f _).mp le_rfl x

theorem IsNorm.dual_norm : IsNorm w (dual w s) := by
  obtain ⟨b,a⟩ := h.basis B hw
  exact a.dualBasis.norm

/-- The dual norm is attained on the unit sphere when the space has positive dimension. -/
theorem IsNorm.dual_minimum [Nontrivial V] (f : Dual K V) :
    IsLeast {t | ∃ x, s x = 0 ∧ w (f x) = t} (dual w s f) := by
  obtain ⟨b,a⟩ := h.basis B hw
  haveI := b.index_nonempty
  obtain ⟨i,hi⟩ := a.dualBasis.minCoord f
  rw [Basis.dualBasis_repr] at hi
  refine ⟨⟨b i,a.unit i,hi⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  simpa only [hx,add_zero] using h.dual_le B hw f x

/-- Duality is symmetric: every vector is normed by a unit covector. -/
theorem IsNorm.norming [Nontrivial V] (x : V) :
    ∃ f : Dual K V, dual w s f = 0 ∧ w (f x) = s x := by
  obtain ⟨b,a⟩ := h.basis B hw
  haveI := b.index_nonempty
  obtain ⟨i,hi⟩ := a.minCoord x
  exact ⟨b.dualBasis i,a.dualBasis.unit i,by rw [Basis.dualBasis_apply,hi]⟩

/-- Isometry of the evaluation into the bidual, also in dimension zero. -/
theorem IsNorm.bidual (x : V) : dual w (dual w s) (Dual.eval K V x) = s x := by
  have d := h.dual_norm B hw
  apply le_antisymm
  · by_cases hx : x = 0
    · rw [hx,h.zero]; exact le_top
    haveI : Nontrivial V := ⟨x,0,hx⟩
    obtain ⟨f,hf,he⟩ := h.norming B hw x
    simpa only [Dual.eval_apply,hf,add_zero,he] using d.dual_le B hw (Dual.eval K V x) f
  · apply (d.dual_iff B hw _ _).mpr
    intro f
    rw [Dual.eval_apply,add_comm]
    exact h.dual_le B hw _ _

/-- A single projection gives extensions preserving the norm exactly,
simultaneously for the entire dual of the subspace. -/
theorem IsNorm.dual_lifting (P : Submodule K V) :
    ∃ L : Dual K P →ₗ[K] Dual K V, (∀ f (x : P), L f x = f x) ∧
      (∀ f, dual w s (L f) = dual w (fun x : P => s x) f) := by
  obtain ⟨r,hr,hc⟩ := h.projection B hw P
  have hp := h.restrict P
  refine ⟨r.dualMap,fun f x => ?_,fun f => ?_⟩
  · rw [LinearMap.dualMap_apply,hr]
  apply le_antisymm
  · apply (hp.dual_iff B hw _ _).mpr
    intro x
    have hi := h.dual_le B hw (r.dualMap f) (x : V)
    rwa [LinearMap.dualMap_apply,hr] at hi
  · apply (h.dual_iff B hw _ _).mpr
    intro x
    exact (add_le_add_right (hc x) _).trans (hp.dual_le B hw f (r x))

theorem IsNorm.extend (P : Submodule K V) (f : Dual K P) :
    ∃ F : Dual K V, (∀ x : P, F x = f x) ∧ dual w s F = dual w (fun x : P => s x) f := by
  obtain ⟨L,hL,he⟩ := h.dual_lifting B hw P
  exact ⟨L f,hL f,he f⟩

/-- Restriction of covectors realizes the entire quotient norm. -/
theorem IsNorm.dual_quotient (P : Submodule K V) :
    IsQuotient P.subtype.dualMap (dual w s) (dual w (fun x : P => s x)) := by
  intro f
  obtain ⟨F,hF,he⟩ := h.extend B hw P f
  refine ⟨fun G hG => ?_,⟨F,LinearMap.ext hF,he⟩⟩
  apply ((h.restrict P).dual_iff B hw _ _).mpr
  intro x
  rw [← hG]
  exact h.dual_le B hw G (x : V)

variable {W : Type*} [AddCommGroup W] [Module K W] {q : W → WithTop ℝ}
    {p : V →ₗ[K] W}

theorem IsQuotient.norm (hq : IsQuotient p s q) : IsNorm w q := by
  obtain ⟨q',hn,hq'⟩ := h.quotient B hw p hq.surjective
  rwa [hq.unique hq']

/-- Pullback along a quotient preserves the dual norm. -/
theorem IsQuotient.dual_pullback [FiniteDimensional K W] (hq : IsQuotient p s q)
    (f : Dual K W) : dual w s (p.dualMap f) = dual w q f := by
  have hn := IsQuotient.norm h B hw hq
  apply le_antisymm
  · apply (hn.dual_iff B hw _ _).mpr
    intro y
    obtain ⟨x,hx,he⟩ := (hq y).2
    have hi := h.dual_le B hw (p.dualMap f) x
    rwa [he,LinearMap.dualMap_apply,hx] at hi
  · apply (h.dual_iff B hw _ _).mpr
    intro x
    exact (add_le_add_right (hq.le x) _).trans (hn.dual_le B hw _ _)

end LeanK6.Orthogonal
