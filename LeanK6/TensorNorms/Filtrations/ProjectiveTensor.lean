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

public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Projective tensor norms, §§5–6

The value is the supremum over finite presentations, as in the manuscript.
We prove attainment in orthonormal coordinates, the pure-tensor formula,
the exact test by products of covectors and the extension of uniform
lower estimates from pure tensors to all tensors. Scalar spherical
completeness and full value group enter only where orthonormal coordinates
or splittings need to be supplied.

Functoriality for contractions does not depend on an adapted basis.
Applying it in both directions to contractive retractions and sections
gives exact compatibility with restrictions and quotients. The one-sided
lemmas require no norm hypothesis on the untouched factor.
-/

noncomputable section
namespace LeanK6.Orthogonal
open Module

universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
variable {w : AddValuation K (WithTop ℝ)} {s : V → WithTop ℝ}
open scoped TensorProduct
variable {W : Type*} [AddCommGroup W] [Module K W] {r : W → WithTop ℝ}
variable {ι κ : Type*} {b : Basis ι K V} {c : Basis κ K W}

/-- A finite presentation with a common lower bound for the sums of
factor values. The empty presentation represents zero. -/
def ProjectiveBound (s : V → WithTop ℝ) (r : W → WithTop ℝ)
    (z : V ⊗[K] W) (t : WithTop ℝ) : Prop :=
  ∃ n : ℕ, ∃ (x : Fin n → V) (y : Fin n → W),
    (∑ i, (x i) ⊗ₜ[K] (y i)) = z ∧ ∀ i, t ≤ s (x i) + r (y i)

/-- The projective tensor norm is the supremum over finite presentations. -/
def projective (s : V → WithTop ℝ) (r : W → WithTop ℝ)
    (z : V ⊗[K] W) : WithTop ℝ :=
  sSup {t | ProjectiveBound s r z t}

variable {z : V ⊗[K] W} {t : WithTop ℝ}

theorem ProjectiveBound.of_sum [Fintype ι] (x : ι → V) (y : ι → W)
    (he : (∑ i, (x i) ⊗ₜ[K] (y i)) = z)
    (ht : ∀ i, t ≤ s (x i) + r (y i)) : ProjectiveBound s r z t := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨_,x ∘ e,y ∘ e,(e.sum_comp (fun i => x i ⊗ₜ[K] y i)).trans he,fun i => ht (e i)⟩

theorem ProjectiveBound.pure (s : V → WithTop ℝ) (r : W → WithTop ℝ)
    (x : V) (y : W) : ProjectiveBound s r (x ⊗ₜ[K] y) (s x + r y) :=
  ⟨1,fun _ => x,fun _ => y,by simp,fun _ => le_rfl⟩

theorem ProjectiveBound.le (ht : ProjectiveBound s r z t) :
    t ≤ projective s r z :=
  le_csSup (s := {t | ProjectiveBound s r z t}) ⟨⊤,fun _ _ => le_top⟩ ht

theorem ProjectiveBound.coord (ht : ProjectiveBound s r z t)
    (a : IsONB w s b) (d : IsONB w r c) (i : ι) (j : κ) :
    t ≤ w ((b.tensorProduct c).repr z (i,j)) := by
  obtain ⟨n,x,y,rfl,h⟩ := ht
  rw [map_sum,sum_apply]
  apply value_sum
  intro k _
  rw [Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,w.map_mul,add_comm]
  exact (h k).trans (add_le_add (a.coord (x k) i) (d.coord (y k) j))

theorem ProjectiveBound.of_coord [Finite ι] [Finite κ]
    (a : IsONB w s b) (d : IsONB w r c)
    (h : ∀ i, t ≤ w ((b.tensorProduct c).repr z i)) : ProjectiveBound s r z t := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let D := b.tensorProduct c
  apply ProjectiveBound.of_sum (fun i : ι × κ => D.repr z i • b i.1) (fun i => c i.2)
  · simpa only [D,Basis.tensorProduct_apply',TensorProduct.smul_tmul'] using D.sum_repr z
  · intro i
    rw [a.norm.smul,a.unit,d.unit,add_zero,add_zero]
    exact h i

/-- Independent of the choice of the two orthonormal bases. -/
theorem IsONB.tensor [Finite ι] [Finite κ] (a : IsONB w s b) (d : IsONB w r c) :
    IsONB w (projective (K := K) s r) (b.tensorProduct c) := by
  intro z t
  have hc := coordinate w (b.tensorProduct c)
  have hmax : IsGreatest {u | ProjectiveBound s r z u} (coordNorm w (b.tensorProduct c) z) := by
    refine ⟨ProjectiveBound.of_coord a d (fun i => hc.coord z i),fun u hu => ?_⟩
    apply (hc z u).mpr
    rintro ⟨i,j⟩
    exact ProjectiveBound.coord hu a d i j
  rw [projective,hmax.csSup_eq]
  exact hc _ _

/-- Every lower bound up to and including the supremum has a finite witness. -/
theorem IsONB.projective_iff [Finite ι] [Finite κ] (a : IsONB w s b) (d : IsONB w r c)
    (z : V ⊗[K] W) (t : WithTop ℝ) : t ≤ projective s r z ↔ ProjectiveBound s r z t :=
  ⟨fun ht => ProjectiveBound.of_coord a d ((a.tensor d z t).mp ht),ProjectiveBound.le⟩

theorem IsONB.pure [Finite ι] [Finite κ] (a : IsONB w s b) (d : IsONB w r c)
    (x : V) (y : W) : projective s r (x ⊗ₜ[K] y) = s x + r y := by
  apply le_antisymm _ (ProjectiveBound.pure _ _ _ _).le
  by_cases hx : x = 0
  · rw [hx,a.zero,WithTop.top_add]; exact le_top
  by_cases hy : y = 0
  · rw [hy,d.zero,WithTop.add_top]; exact le_top
  have : Nontrivial V := ⟨x,0,hx⟩
  have : Nontrivial W := ⟨y,0,hy⟩
  have := b.index_nonempty
  have := c.index_nonempty
  obtain ⟨i,hi⟩ := a.minCoord x
  obtain ⟨j,hj⟩ := d.minCoord y
  have he := (a.tensor d).coord (x ⊗ₜ[K] y) (i,j)
  rwa [Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,w.map_mul,hi,hj,add_comm] at he

/-- Each member of the tensor dual basis is the corresponding simple
tensor of the two coordinate functionals. -/
theorem dual_coord [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (b : Basis ι K V) (c : Basis κ K W) (i : ι) (j : κ) :
    TensorProduct.dualDistrib K V W (b.dualBasis i ⊗ₜ[K] c.dualBasis j) =
      (b.tensorProduct c).dualBasis (i,j) := by
  apply TensorProduct.ext'
  intro x y
  rw [TensorProduct.dualDistrib_apply,Basis.dualBasis_apply,Basis.dualBasis_apply,
    Basis.dualBasis_apply,Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,mul_comm]

/-- Exact testing on pure dual tensors. In particular the two-sided
comparison can be proved by bounding only products of covectors. -/
theorem IsONB.test [Finite ι] [Finite κ] (a : IsONB w s b) (d : IsONB w r c)
    (z : V ⊗[K] W) (t : WithTop ℝ) :
    t ≤ projective s r z ↔ ∀ f : Dual K V, ∀ g : Dual K W,
      (dual w s f + dual w r g) + t ≤
        w (TensorProduct.dualDistrib K V W (f ⊗ₜ[K] g) z) := by
  classical
  constructor
  · intro ht f g
    obtain ⟨n,x,y,rfl,he⟩ := (a.projective_iff d z t).mp ht
    rw [map_sum]
    apply value_sum
    intro i _
    rw [TensorProduct.dualDistrib_apply,w.map_mul]
    apply le_trans (add_le_add_right (he i) (dual w s f + dual w r g))
    rw [add_add_add_comm]
    exact add_le_add ((a.dual_iff f _).mp le_rfl _) ((d.dual_iff g _).mp le_rfl _)
  · intro ht
    apply (a.tensor d z t).mpr
    rintro ⟨i,j⟩
    have h := ht (b.dualBasis i) (c.dualBasis j)
    rwa [a.dualBasis.unit,d.dualBasis.unit,zero_add,zero_add,dual_coord,
      Basis.dualBasis_apply] at h

theorem projective_nonempty (s : V → WithTop ℝ) (r : W → WithTop ℝ) (z : V ⊗[K] W) :
    {t | ProjectiveBound s r z t}.Nonempty := by
  obtain ⟨F,hF⟩ := TensorProduct.exists_finset z
  obtain ⟨t,ht⟩ := finite_threshold (fun i : F => s i.val.1 + r i.val.2)
  refine ⟨t,ProjectiveBound.of_sum (fun i : F => i.val.1) (fun i => i.val.2) ?_
    ((ht t).mp le_rfl)⟩
  exact (F.sum_coe_sort (fun i => i.1 ⊗ₜ[K] i.2)).trans hF.symm

variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
  {s' : V' → WithTop ℝ} {r' : W' → WithTop ℝ}

/-- A universal estimate on pure tensors holds on the entire space, with
the same additive shift and without dependence on the number of terms. -/
theorem IsONB.pure_estimate [Finite ι] [Finite κ] (a : IsONB w s b)
    (d : IsONB w r c) (h : IsNorm w s') (F : (V ⊗[K] W) →ₗ[K] V')
    (δ : WithTop ℝ) (hF : ∀ x y, δ + (s x + r y) ≤ s' (F (x ⊗ₜ[K] y)))
    (z : V ⊗[K] W) : δ + projective s r z ≤ s' (F z) := by
  obtain ⟨n,x,y,he,ht⟩ := (a.projective_iff d z _).mp le_rfl
  have hsum : δ + projective s r z ≤ s' (∑ i, F (x i ⊗ₜ[K] y i)) := by
    apply h.sum
    intro i _
    exact (add_le_add_right (ht i) _).trans (hF _ _)
  rwa [← map_sum,he] at hsum

/-- Functoriality for contractions does not require any choice of basis. -/
theorem projective_map (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (hf : ∀ x, s x ≤ s' (f x)) (hg : ∀ y, r y ≤ r' (g y))
    (z : V ⊗[K] W) : projective s r z ≤ projective s' r' (TensorProduct.map f g z) := by
  apply csSup_le (projective_nonempty _ _ _)
  rintro t ⟨n,x,y,rfl,ht⟩
  apply ProjectiveBound.le
  refine ⟨n,f ∘ x,g ∘ y,?_,fun i => (ht i).trans (add_le_add (hf _) (hg _))⟩
  simp only [map_sum,TensorProduct.map_tmul,Function.comp_apply]

theorem tensor_inverse (f : V →ₗ[K] V') (g : W →ₗ[K] W') (u : V' →ₗ[K] V)
    (v : W' →ₗ[K] W) (hf : ∀ x, u (f x) = x) (hg : ∀ y, v (g y) = y) (z : V ⊗[K] W) :
    TensorProduct.map u v (TensorProduct.map f g z) = z := by
  have hu : u.comp f = LinearMap.id := LinearMap.ext hf
  have hv : v.comp g = LinearMap.id := LinearMap.ext hg
  rw [TensorProduct.map_map,hu,hv,TensorProduct.map_id,LinearMap.id_apply]

/-- Tensoring two isometric inclusions with contractive retractions is
again isometric, even without choosing an adapted tensor basis. -/
theorem projective_embedding (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (u : V' →ₗ[K] V) (v : W' →ₗ[K] W) (hf : ∀ x, u (f x) = x)
    (hg : ∀ y, v (g y) = y) (hf' : ∀ x, s x ≤ s' (f x))
    (hg' : ∀ y, r y ≤ r' (g y)) (hu' : ∀ x, s' x ≤ s (u x)) (hv' : ∀ y, r' y ≤ r (v y))
    (z : V ⊗[K] W) : projective s' r' (TensorProduct.map f g z) = projective s r z := by
  apply le_antisymm _ (projective_map f g hf' hg' z)
  have h := projective_map u v hu' hv' (TensorProduct.map f g z)
  rwa [tensor_inverse f g u v hf hg] at h

/-- Split contractions and their sections also give quotient norms. -/
theorem projective_section (f : V →ₗ[K] V') (g : W →ₗ[K] W')
    (u : V' →ₗ[K] V) (v : W' →ₗ[K] W) (hf : ∀ x, f (u x) = x)
    (hg : ∀ y, g (v y) = y) (hf' : ∀ x, s x ≤ s' (f x))
    (hg' : ∀ y, r y ≤ r' (g y)) (hu' : ∀ x, s' x ≤ s (u x)) (hv' : ∀ y, r' y ≤ r (v y)) :
    IsQuotient (TensorProduct.map f g) (projective s r) (projective s' r') := by
  intro z
  refine ⟨fun x hx => hx ▸ projective_map f g hf' hg' x,
    ⟨TensorProduct.map u v z,tensor_inverse u v f g hf hg z,?_⟩⟩
  exact projective_embedding u v f g hf hg hu' hv' hf' hg' z

variable [FiniteDimensional K V] [FiniteDimensional K W]
    (h : IsNorm w s) (k : IsNorm w r) (B : ScalarBalls w) (hw : Function.Surjective w)
include h k B hw

theorem IsNorm.projective_norm : IsNorm w (projective (K := K) s r) := by
  obtain ⟨b,a⟩ := h.basis B hw
  obtain ⟨c,d⟩ := k.basis B hw
  exact (a.tensor d).norm

theorem IsNorm.projective_iff (z : V ⊗[K] W) (t : WithTop ℝ) :
    t ≤ projective s r z ↔ ProjectiveBound s r z t := by
  obtain ⟨b,a⟩ := h.basis B hw
  obtain ⟨c,d⟩ := k.basis B hw
  exact a.projective_iff d z t

theorem IsNorm.projective_pure (x : V) (y : W) :
    projective s r (x ⊗ₜ[K] y) = s x + r y := by
  obtain ⟨b,a⟩ := h.basis B hw
  obtain ⟨c,d⟩ := k.basis B hw
  exact a.pure d _ _

theorem IsNorm.projective_test (z : V ⊗[K] W) (t : WithTop ℝ) :
    t ≤ projective s r z ↔ ∀ f : Dual K V, ∀ g : Dual K W,
      (dual w s f + dual w r g) + t ≤
        w (TensorProduct.dualDistrib K V W (f ⊗ₜ[K] g) z) := by
  obtain ⟨b,a⟩ := h.basis B hw
  obtain ⟨c,d⟩ := k.basis B hw
  exact a.test d _ _

theorem IsNorm.projective_shift (h' : IsNorm w s') (F : (V ⊗[K] W) →ₗ[K] V')
    (δ : WithTop ℝ) (hF : ∀ x y, δ + (s x + r y) ≤ s' (F (x ⊗ₜ[K] y)))
    (z : V ⊗[K] W) : δ + projective s r z ≤ s' (F z) := by
  obtain ⟨b,a⟩ := h.basis B hw
  obtain ⟨c,d⟩ := k.basis B hw
  exact a.pure_estimate d h' F δ hF z

/-- Restriction and projective tensor product commute. -/
theorem IsNorm.tensor_restrict (P : Submodule K V) (Q : Submodule K W)
    (z : P ⊗[K] Q) :
    projective s r (TensorProduct.map P.subtype Q.subtype z) =
      projective (fun x : P => s x) (fun y : Q => r y) z := by
  obtain ⟨u,hu,hc⟩ := h.projection B hw P
  obtain ⟨v,hv,hd⟩ := k.projection B hw Q
  exact projective_embedding P.subtype Q.subtype u v hu hv
    (fun _ => le_rfl) (fun _ => le_rfl) hc hd z

/-- Taking quotient norms before or after tensoring gives the same result. -/
theorem IsQuotient.tensor {f : V →ₗ[K] V'} {g : W →ₗ[K] W'}
    (hf : IsQuotient f s s') (hg : IsQuotient g r r') :
    IsQuotient (TensorProduct.map f g) (projective s r) (projective s' r') := by
  obtain ⟨u,hu,hc⟩ := h.splitting B hw f hf
  obtain ⟨v,hv,hd⟩ := k.splitting B hw g hg
  exact projective_section f g u v hu hv hf.le hg.le
    (fun x => (hc x).ge) (fun y => (hd y).ge)

omit k [FiniteDimensional K W] in
theorem IsNorm.restrict_left (P : Submodule K V) (r : W → WithTop ℝ) (z : P ⊗[K] W) :
    projective s r (TensorProduct.map P.subtype LinearMap.id z) =
      projective (fun x : P => s x) r z := by
  obtain ⟨u,hu,hc⟩ := h.projection B hw P
  exact projective_embedding P.subtype LinearMap.id u LinearMap.id hu (fun _ => rfl)
    (fun _ => le_rfl) (fun _ => le_rfl) hc (fun _ => le_rfl) z

omit h [FiniteDimensional K V] in
theorem IsNorm.restrict_right (s : V → WithTop ℝ) (Q : Submodule K W) (z : V ⊗[K] Q) :
    projective s r (TensorProduct.map LinearMap.id Q.subtype z) =
      projective s (fun y : Q => r y) z := by
  obtain ⟨v,hv,hd⟩ := k.projection B hw Q
  exact projective_embedding LinearMap.id Q.subtype LinearMap.id v (fun _ => rfl) hv
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) hd z

omit k [FiniteDimensional K W] in
theorem IsQuotient.tensor_left {f : V →ₗ[K] V'} (hf : IsQuotient f s s') (r : W → WithTop ℝ) :
    IsQuotient (TensorProduct.map f LinearMap.id) (projective s r) (projective s' r) := by
  obtain ⟨u,hu,hc⟩ := h.splitting B hw f hf
  exact projective_section f LinearMap.id u LinearMap.id hu (fun _ => rfl)
    hf.le (fun _ => le_rfl) (fun x => (hc x).ge) (fun _ => le_rfl)

omit h [FiniteDimensional K V] in
theorem IsQuotient.tensor_right (s : V → WithTop ℝ) {g : W →ₗ[K] W'}
    (hg : IsQuotient g r r') :
    IsQuotient (TensorProduct.map LinearMap.id g) (projective s r) (projective s r') := by
  obtain ⟨v,hv,hd⟩ := k.splitting B hw g hg
  exact projective_section LinearMap.id g LinearMap.id v (fun _ => rfl) hv
    (fun _ => le_rfl) hg.le (fun _ => le_rfl) (fun y => (hd y).ge)

end LeanK6.Orthogonal
