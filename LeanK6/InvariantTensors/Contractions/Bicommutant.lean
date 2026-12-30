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

public import LeanK6.InvariantTensors.Contractions.Orbitals

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# A finite-group double centralizer and product Schur-Weyl

Average a projection from all matrices onto the span of the representation. Its
column-to-column maps belong to the commutant. A matrix in the double commutant
therefore intertwines the averaged projection on the left. Applying this relation to
the identity matrix gives the claim. Division by the group order takes place in the
fraction field.
-/
noncomputable section
namespace LeanK6.IntegralTensors

namespace DoubleCentralizer

variable {G X K : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X] [Field K]

def unitEntry (K : Type*) [Field K] (i j : X) : Matrix X X K :=
  Matrix.of fun u v => if i = u then if j = v then 1 else 0 else 0

theorem diag_sum : (∑ i : X, unitEntry K i i) = 1 := by
  ext x y
  simp [Matrix.sum_apply,unitEntry,Matrix.one_apply]

theorem expand (A : Matrix X X K) (i j : X) :
    A * unitEntry K i j = ∑ r, A r i • unitEntry K r j := by
  ext x y
  simp only [Matrix.sum_apply,Matrix.mul_apply,unitEntry,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq,
    Fintype.sum_ite_eq']

def part (P : Matrix X X K →ₗ[K] Matrix X X K) (s t : X) : Matrix X X K :=
  Matrix.of fun i j => P (unitEntry K j s) i t

theorem part_mul (P : Matrix X X K →ₗ[K] Matrix X X K)
    (A : Matrix X X K) (s t i j : X) :
    (part P s t * A) i j = P (A * unitEntry K j s) i t := by
  rw [expand,map_sum]
  simp only [Matrix.mul_apply,part,Matrix.of_apply,Matrix.sum_apply,map_smul,
    Matrix.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem part_commutes (P : Matrix X X K →ₗ[K] Matrix X X K)
    (A : Matrix X X K) (h : ∀ B, P (A * B) = A * P B) (s t : X) :
    Commute (part P s t) A := by
  unfold Commute SemiconjBy
  ext i j
  rw [part_mul,h]
  rfl

theorem intertwines (P : Matrix X X K →ₗ[K] Matrix X X K)
    (A : Matrix X X K) (h : ∀ s t, Commute A (part P s t)) :
    P A = A * P 1 := by
  have hh (s : X) : P (A * unitEntry K s s) = A * P (unitEntry K s s) := by
    ext i t
    rw [← part_mul,← (h s t).eq]
    rfl
  calc
    P A = P (A * ∑ i : X, unitEntry K i i) := by rw [diag_sum,Matrix.mul_one]
    _ = A * P (∑ i : X, unitEntry K i i) := by
      rw [Matrix.mul_sum,map_sum,map_sum,Matrix.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => hh s)
    _ = _ := by rw [diag_sum]

variable (ρ : G →* Matrix X X K)

def average (P : Matrix X X K →ₗ[K] Matrix X X K) :
    Matrix X X K →ₗ[K] Matrix X X K :=
  ∑ g : G, (LinearMap.mulLeft K (ρ g⁻¹)).comp (P.comp (LinearMap.mulLeft K (ρ g)))

theorem average_apply (P : Matrix X X K →ₗ[K] Matrix X X K) (A : Matrix X X K) :
    average ρ P A = ∑ g : G, ρ g⁻¹ * P (ρ g * A) := by
  simp only [average,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply]

theorem average_intertwines (P : Matrix X X K →ₗ[K] Matrix X X K)
    (h : G) (A : Matrix X X K) :
    average ρ P (ρ h * A) = ρ h * average ρ P A := by
  rw [average_apply,average_apply,Matrix.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight h) (fun g => ρ h * (ρ g⁻¹ * P (ρ g * A)))]
  refine Finset.sum_congr rfl fun g _ => ?_
  change ρ g⁻¹ * P (ρ g * (ρ h * A)) = ρ h * (ρ (g*h)⁻¹ * P (ρ (g*h) * A))
  rw [← Matrix.mul_assoc,← map_mul,← Matrix.mul_assoc,← map_mul,mul_inv_rev,
    mul_inv_cancel_left]

theorem stable (g : G) {A : Matrix X X K} (hA : A ∈ Submodule.span K (Set.range ρ)) :
    ρ g * A ∈ Submodule.span K (Set.range ρ) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hA
  obtain ⟨a,rfl⟩ := hA
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [Matrix.mul_smul,← map_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem in_span (M : Matrix X X K) (hc : (Fintype.card G : K) ≠ 0)
    (h : ∀ A : Matrix X X K, (∀ g, Commute A (ρ g)) → Commute M A) :
    M ∈ Submodule.span K (Set.range ρ) := by
  let S := Submodule.span K (Set.range ρ)
  obtain ⟨P₀,hP₀⟩ := LinearMap.exists_leftInverse_of_injective S.subtype S.ker_subtype
  let P := S.subtype.comp P₀
  have hP (g : G) : P (ρ g) = ρ g := by
    let x : S := ⟨ρ g,Submodule.subset_span (Set.mem_range_self _)⟩
    exact congrArg S.subtype (LinearMap.congr_fun hP₀ x)
  have h1 : average ρ P 1 = (Fintype.card G : K) • (1 : Matrix X X K) := by
    rw [average_apply]
    simp only [Matrix.mul_one,hP,← map_mul,inv_mul_cancel,map_one,
      Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hm : average ρ P M ∈ S := by
    rw [average_apply]
    exact S.sum_mem fun g _ => stable ρ g⁻¹ (P₀ (ρ g * M)).property
  have hi := intertwines (average ρ P) M (fun s t => h _ fun g =>
    part_commutes _ _ (average_intertwines ρ P g) s t)
  rw [hi,h1,Matrix.mul_smul,Matrix.mul_one] at hm
  exact (S.smul_mem_iff hc).mp hm

end DoubleCentralizer

namespace Orbit.Placement
open LeanK6.GroundField Permutation

variable {I J : Type*} {d : I → ℕ} {s t : J → List I} {r n : ℕ}
  {j : Fin r → J} {F : Frame n} {p : ℕ} [Fact p.Prime]

theorem schur_weyl (B : Placement d s t j F)
    {T : Slice d s t j → PadicAlgCl p} (h : Invariant d s t j T) :
    B.reordered T ∈ Submodule.span (PadicAlgCl p) (Set.range (F.shuffler (PadicAlgCl p))) :=
  DoubleCentralizer.in_span _ _
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (B.bicommutant h)

end Orbit.Placement
end LeanK6.IntegralTensors
