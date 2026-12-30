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

public import LeanK6.Rigidity.PeriodMaps.Affine

@[expose] public section

/-!
# Disk coinvariants, Hochschild periods and boundary descent (§§4.1–4.5)

For a fixed homogeneous component, the period argument combines the
chamber data, homological surjectivity from §3.4, and the boundary
restriction map.
-/

noncomputable section
namespace LeanK6.PeriodMaps
open LinearMap

variable {K A B C D : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]

/-- Descent of an invariant functional through disk braid coinvariants follows from the
kernel inclusion. -/
theorem disk_descent {ι : Type*} (β : ι → Module.End K A) (p : A →ₗ[K] B)
    (onto : Function.Surjective p)
    (relations : ker p ≤ Submodule.span K {z | ∃ i x, β i x - x = z})
    (ω : Module.Dual K A) (inv : ∀ i x, ω (β i x) = ω x) :
    ∃! η : Module.Dual K B, η.comp p = ω := by
  have hle : ker p ≤ ker ω := by
    refine relations.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, x, rfl⟩
    rw [SetLike.mem_coe, mem_ker, map_sub, inv, sub_self]
  have hm : ω ∈ range p.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun _ h => mem_ker.mp (hle h)
  obtain ⟨η,hη⟩ := hm
  exact ⟨η,hη,fun _ h => dualMap_injective_of_surjective onto (h.trans hη.symm)⟩

/-- Sewing consistency after passage to the quotient: equality on the
uncut block determines equality after projection. -/
theorem common_quotient (p : A →ₗ[K] B) (onto : Function.Surjective p)
    (v w : B →ₗ[K] C) (h : v.comp p = w.comp p) : v = w := by
  ext x
  obtain ⟨a,rfl⟩ := onto x
  exact LinearMap.congr_fun h a

/-- Multiplication is invariant under the internal twist even if the twist acts
nontrivially on the source. -/
theorem twist_after_multiplication (m : A →ₗ[K] B) (θ : Module.End K A)
    (τ : Module.End K B) (nat : m.comp θ = τ.comp m) (out : τ = 1)
    (v : B →ₗ[K] C) : (v.comp m).comp θ = v.comp m := by
  ext x
  simpa [out] using congrArg v (LinearMap.congr_fun nat x)

/-- If a four-point interval reverses under rotation, its endpoint
difference changes sign. -/
theorem cyclic_difference {E : Type*} [AddCommGroup E] (x y : E) :
    y - x = -(x - y) := (neg_sub x y).symm

/-- The edge orientations determine all signs. The long path follows de, bc, ea and the
short path follows ab, cd. -/
theorem pentagon_difference {E : Type*} [AddCommGroup E] (x y z t u : E) :
    (t - z) - (u - x) + (z - y) - (t - u) + (y - x) = 0 := by abel

/-- A four-slot functional written in chain order (e,a,b,c). -/
def hhValue {R E : Type*} [Mul R] [AddCommGroup E]
    (ξ : R → R → R → R → E) (e a b c d : R) : E :=
  ξ (e*a) b c d - ξ e (a*b) c d + ξ e a (b*c) d -
    ξ e a b (c*d) + ξ (d*e) a b c

/-- The first unit case requires the orientation reversal. -/
theorem unit_slots {R E : Type*} [Monoid R] [AddCommGroup E]
    (ξ : R → R → R → R → E)
    (norm : ∀ a b c, ξ 1 a b c = 0 ∧ ξ a 1 b c = 0 ∧
      ξ a b 1 c = 0 ∧ ξ a b c 1 = 0)
    (cyc : ∀ a b c d, ξ a b c d = -ξ d a b c)
    (e a b c d : R) (h : e = 1 ∨ a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) :
    hhValue ξ e a b c d = 0 := by
  have ne := fun x y z => (norm x y z).1
  have na := fun x y z => (norm x y z).2.1
  have nb := fun x y z => (norm x y z).2.2.1
  have nc := fun x y z => (norm x y z).2.2.2
  rcases h with rfl|rfl|rfl|rfl|rfl
  · simp only [hhValue, one_mul, mul_one, ne, sub_zero, add_zero, cyc a b c d,
      neg_add_cancel]
  · simp [hhValue, na]
  · simp [hhValue, na, nb]
  · simp [hhValue, nb, nc]
  · simp [hhValue, nc]

/-- The endpoint differences are determined by the values of a primitive at the five
lifted corners. -/
theorem positive_slots {R E : Type*} [Mul R] [AddCommGroup E]
    (ξ : R → R → R → R → E) (e a b c d : R)
    (primitive : ∃ x y z t u : E,
      ξ (e*a) b c d = t - z ∧ ξ e (a*b) c d = u - x ∧
      ξ e a (b*c) d = z - y ∧ ξ e a b (c*d) = t - u ∧
      ξ (d*e) a b c = y - x) : hhValue ξ e a b c d = 0 := by
  obtain ⟨x,y,z,t,u,ea,ab,bc,cd,de⟩ := primitive
  rw [hhValue, ea, ab, bc, cd, de, pentagon_difference]

/-- The five-edge calculation and the unit cases extend by linearity from any spanning
family of homogeneous elementary tensors indexed by I. -/
theorem boundary_zero {I R : Type*} [Monoid R] (v : I → D)
    (gen : Submodule.span K (Set.range v) = ⊤)
    (slots : I → R × R × R × R × R)
    (b₄ : D →ₗ[K] C) (ξ : Module.Dual K C) (f : R → R → R → R → K)
    (evaluate : ∀ i, let (e,a,b,c,d) := slots i; ξ (b₄ (v i)) = hhValue f e a b c d)
    (norm : ∀ a b c, f 1 a b c = 0 ∧ f a 1 b c = 0 ∧
      f a b 1 c = 0 ∧ f a b c 1 = 0)
    (cyc : ∀ a b c d, f a b c d = -f d a b c)
    (chamber : ∀ i, let (e,a,b,c,d) := slots i
      (e = 1 ∨ a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) ∨
      ∃ x y z t u : K, f (e*a) b c d = t - z ∧ f e (a*b) c d = u - x ∧
        f e a (b*c) d = z - y ∧ f e a b (c*d) = t - u ∧ f (d*e) a b c = y - x) :
    range b₄ ≤ ker ξ := by
  rw [range_le_ker_iff, ← ker_eq_top, eq_top_iff, ← gen, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe, mem_ker, comp_apply]
  have ev := evaluate i
  have hc := chamber i
  obtain ⟨e,a,b,c,d,h⟩ : ∃ e a b c d, slots i = (e,a,b,c,d) := by
    obtain ⟨e,a,b,c,d⟩ := slots i
    exact ⟨e,a,b,c,d,rfl⟩
  simp only [h] at ev hc
  rw [ev]
  rcases hc with hu | hp
  · exact unit_slots f norm cyc _ _ _ _ _ hu
  · exact positive_slots f _ _ _ _ _ hp

/-- By §3.4 every cycle has an invariant representative modulo boundaries. -/
theorem invariant_coboundary (b₃ : C →ₗ[K] B) (b₄ : D →ₗ[K] C)
    (R₃ : Submodule K C) (ξ : Module.Dual K C)
    (hh : ker b₃ ≤ R₃ ⊔ range b₄) (unitLabels : R₃ ≤ ker ξ)
    (closed : range b₄ ≤ ker ξ)
    (H₂ : Module.End K B) (H₃ : Module.End K C)
    (proj : H₂.comp H₂ = H₂) (inv : ξ.comp H₃ = ξ)
    (compat : H₂.comp b₃ = b₃.comp H₃) :
    ∃ φ : Module.Dual K B, φ.comp H₂ = φ ∧ φ.comp b₃ = ξ := by
  have hk : ker b₃ ≤ ker ξ := hh.trans (sup_le unitLabels closed)
  have hr : ξ ∈ range b₃.dualMap := by
    rw [range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun _ h => mem_ker.mp (hk h)
  obtain ⟨ψ, hψ⟩ := hr
  change ψ.comp b₃ = ξ at hψ
  refine ⟨ψ.comp H₂, ?_, ?_⟩
  · rw [comp_assoc, proj]
  · rw [comp_assoc, compat, ← comp_assoc, hψ, inv]

/-- §4.4. On the four fixed slots, the two pairs of multiplication maps give the two
brackets. Invariance of the merged maps under inertia after Haar projection gives a
coboundary criterion for the affine cocycle of the descended form. -/
theorem four_point_principal {G : Type*} [Group G]
    (p : Period K G (Module.Dual K A)) (g₀ g₁ : G) (rot : Set G)
    (gen : Subgroup.closure (insert g₀ (insert g₁ rot)) = ⊤)
    (mark : ∀ g ∈ rot, ∀ z, p.act g z = z)
    (b₃ : C →ₗ[K] B) (b₄ : D →ₗ[K] C)
    (R₃ : Submodule K C) (ξ : Module.Dual K C)
    (hh : ker b₃ ≤ R₃ ⊔ range b₄) (unitLabels : R₃ ≤ ker ξ)
    (closed : range b₄ ≤ ker ξ)
    (H₂ : Module.End K B) (H₃ : Module.End K C)
    (proj : H₂.comp H₂ = H₂) (inv : ξ.comp H₃ = ξ)
    (compat : H₂.comp b₃ = b₃.comp H₃)
    (i : A →ₗ[K] C) (ea bc ab ce : A →ₗ[K] B)
    (faces : b₃.comp i = (ea + bc) - (ab + ce))
    (b₀ : p.b g₀ = 0) (b₁ : p.b g₁ = ξ.comp i - p.T g₁ (ξ.comp i))
    (inertia₀ : ∀ φ : Module.Dual K B, φ.comp H₂ = φ →
      p.T g₀ (φ.comp ab) = φ.comp ab ∧ p.T g₀ (φ.comp ce) = φ.comp ce)
    (inertia₁ : ∀ φ : Module.Dual K B, φ.comp H₂ = φ →
      p.T g₁ (φ.comp ea) = φ.comp ea ∧ p.T g₁ (φ.comp bc) = φ.comp bc) :
    p.Principal := by
  obtain ⟨φ,hi,hφ⟩ := invariant_coboundary b₃ b₄ R₃ ξ hh unitLabels closed
    H₂ H₃ proj inv compat
  have split : ξ.comp i = (φ.comp ea + φ.comp bc) - (φ.comp ab + φ.comp ce) := by
    rw [← hφ, comp_assoc, faces, comp_sub, comp_add, comp_add]
  apply p.principal_iff.mpr
  refine ⟨_, p.four_point_fixed gen mark b₀ b₁ split ?_ ?_⟩
  · rw [map_add, (inertia₀ φ hi).1, (inertia₀ φ hi).2]
  · rw [map_add, (inertia₁ φ hi).1, (inertia₁ φ hi).2]

end LeanK6.PeriodMaps
