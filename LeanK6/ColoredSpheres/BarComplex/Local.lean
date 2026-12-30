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

public import LeanK6.ColoredSpheres.BarComplex.Sep
public import Mathlib.RingTheory.Nakayama

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# §3.3: local freeness and separability from closed-fiber data

The algebra A has not been assumed free or flat. The role of the Haar
projection is precisely to provide a linear functional on A lifting a
nonzero multiple of the regular trace on the fiber. The regular trace
of A itself is only used *after* freeness is established.
-/
noncomputable section
open Module
namespace LeanK6.ColoredSpheres

variable {R A ι P k F : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P]
  [Field k] [Ring F] [Algebra k F]

/-- Gram matrix on a free source for a map to a possibly nonfree
algebra. No symmetry of the testing functional is needed. -/
def testGram (e : Basis ι R P) (q : P →ₗ[R] A) (l : A →ₗ[R] R) : Matrix ι ι R :=
  fun i j => l (q (e i) * q (e j))

theorem test_injective (e : Basis ι R P) (q : P →ₗ[R] A) (l : A →ₗ[R] R)
    (h : IsUnit (testGram e q l).det) : Function.Injective q := by
  have row (x : P) (i : ι) : (testGram e q l).mulVec (fun j => e.repr x j) i =
      l (q (e i) * q x) := by
    conv_rhs => rw [← e.sum_repr x, map_sum, Finset.mul_sum, map_sum]
    simp only [Matrix.mulVec, dotProduct, testGram, map_smul, Algebra.mul_smul_comm,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  intro x y hxy
  apply e.ext_elem
  have he : (fun i => e.repr x i) = (fun i => e.repr y i) := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr h)
    funext i
    rw [row, row, hxy]
  exact congrFun he

/-- Coordinate transport for a compatible fiber basis. -/
theorem fiber_coord (e : Basis ι R A) (b : Basis ι k F)
    (r : R →+* k) (p : A →+* F)
    (hp : ∀ (c : R) (x : A), p (c • x) = r c • p x)
    (hb : ∀ i, p (e i) = b i) (x : A) (i : ι) :
    r (e.repr x i) = b.repr (p x) i := by
  conv_rhs => rw [← Basis.coord_apply, ← e.sum_repr x, map_sum]
  simp only [hp, hb, map_sum, map_smul]
  simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]

theorem fiber_reg (e : Basis ι R A) (b : Basis ι k F)
    (r : R →+* k) (p : A →+* F)
    (hp : ∀ (c : R) (x : A), p (c • x) = r c • p x)
    (hb : ∀ i, p (e i) = b i) (x : A) : r (reg R A x) = reg k F (p x) := by
  change r (LinearMap.trace R A (Algebra.lmul R A x)) =
    LinearMap.trace k F (Algebra.lmul k F (p x))
  rw [LinearMap.trace_eq_matrix_trace R e, LinearMap.trace_eq_matrix_trace k b]
  simp only [Matrix.trace, map_sum, Matrix.diag_apply, LinearMap.toMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  change r (e.repr (x * e i) i) = b.repr (p x * b i) i
  rw [fiber_coord e b r p hp hb, map_mul, hb]

variable [IsLocalRing R]

/-- Nonvanishing modulo the maximal ideal implies invertibility. -/
theorem unitOfReduction (r : R →+* k)
    (hr : ∀ x ∈ IsLocalRing.maximalIdeal R, r x = 0)
    (G : Matrix ι ι R) (h : (r.mapMatrix G).det ≠ 0) : IsUnit G.det := by
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← RingHom.map_det] at h
  exact fun hx => h (hr _ hx)

/-- Over a local ring, the compatible lift of the normalized trace and the fiber
hypotheses yield both bijectivity and a bimodule splitting. -/
theorem localFreeSplit [Module.Finite R A]
    (e : Basis ι R P) (q : P →ₗ[R] A) (l : A →ₗ[R] R)
    (r : R →+* k) (p : A →+* F) (b : Basis ι k F)
    (hr : ∀ x ∈ IsLocalRing.maximalIdeal R, r x = 0)
    (hp : ∀ (c : R) (x : A), p (c • x) = r c • p x)
    (hb : ∀ i, p (q (e i)) = b i)
    (hrsur : Function.Surjective r)
    (hk : ∀ x, p x = 0 → x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A))
    (hl : ∃ c : k, c ≠ 0 ∧ ∀ x : A, r (l x) = c * reg k F (p x))
    (hg : (gram b).det ≠ 0) :
    Function.Bijective q ∧ Nonempty (SplitMul R A) := by
  obtain ⟨c,hc,hl⟩ := hl
  have hs : ⊤ ≤ LinearMap.range q ⊔ IsLocalRing.maximalIdeal R • (⊤ : Submodule R A) := by
    intro x _
    choose u hu using fun i => hrsur (b.repr (p x) i)
    let y := ∑ i, u i • e i
    have hy : p (q y) = p x := by
      simp only [y, map_sum, map_smul, hp, hu, hb]
      exact b.sum_repr _
    exact Submodule.mem_sup.mpr
      ⟨q y, ⟨y,rfl⟩, x - q y, hk _ (by rw [map_sub,hy,sub_self]), add_sub_cancel _ _⟩
  have hsurj : Function.Surjective q := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top _ hs
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
  have hinj : Function.Injective q := by
    apply test_injective e q l
    apply unitOfReduction r hr
    have he : r.mapMatrix (testGram e q l) = c • gram b := by
      ext i j
      change r (l (q (e i) * q (e j))) = c * reg k F (b i * b j)
      rw [hl, map_mul, hb, hb]
    rw [he, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hg
  refine ⟨⟨hinj,hsurj⟩,?_⟩
  let t := e.map (LinearEquiv.ofBijective q ⟨hinj,hsurj⟩)
  have ht : ∀ i, p (t i) = b i := by
    intro i
    simpa only [t, Basis.map_apply, LinearEquiv.ofBijective_apply] using hb i
  apply splitOfDet t
  apply unitOfReduction r hr
  have he : r.mapMatrix (gram t) = gram b := by
    ext i j
    change r (reg R A (t i * t j)) = reg k F (b i * b j)
    rw [fiber_reg t b r p hp ht, map_mul, ht, ht]
  rwa [he]

end LeanK6.ColoredSpheres

