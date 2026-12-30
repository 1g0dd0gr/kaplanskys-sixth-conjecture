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

public import LeanK6.InvariantTensors.Contractions.Commute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Integral gauge points in each tensor-power block

The box of matrices 1+pA with natural-number entries in A has infinite
sides and consists of integral gauges: reduce the determinant modulo
the maximal ideal. This works simultaneously in every color.
-/
noncomputable section
namespace LeanK6.IntegralTensors
namespace Permutation.Frame

variable {n : ℕ} (F : Frame n) {K : Type*}

abbrev Cell := Σ c : Fin F.factors, Fin (F.rank c) × Fin (F.rank c)

def array (x : F.Cell → K) : F.Family K :=
  fun c => Matrix.of fun i j => x ⟨c,i,j⟩

end Permutation.Frame
namespace Orbit
open LeanK6.GroundField Permutation IsLocalRing
variable {I J : Type*} {d : I → ℕ} {s t : J → List I} {r n : ℕ}
  {j : Fin r → J} {F : Frame n} (p : ℕ) [hp : Fact p.Prime]

theorem residue_prime : residue (integers p) (p : integers p) = 0 := by
  by_contra he
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp he
  apply inv_prime_not_integral (p := p)
  rw [← integral_iff]
  have hinv := congrArg (integers p).subtype (u.mul_inv)
  rw [map_mul,hu,map_natCast,map_one] at hinv
  rw [inv_eq_of_mul_eq_one_right hinv]
  exact (↑u⁻¹ : integers p).property

theorem grid_det {m : ℕ} (A : Matrix (Fin m) (Fin m) (integers p)) :
    IsUnit (1 + (p : integers p) • A).det := by
  apply (residue_ne_zero_iff_isUnit _).mp
  let φ := residue (integers p)
  have he : φ.mapMatrix (1 + (p : integers p) • A) = 1 := by
    rw [map_add,map_one]
    suffices φ.mapMatrix ((p : integers p) • A) = 0 by rw [this,add_zero]
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,map_mul,φ,residue_prime,zero_mul,Matrix.zero_apply]
  rw [RingHom.map_det,he,Matrix.det_one]
  exact one_ne_zero

def gaugeOf (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (integers p))
    (h : ∀ i, IsUnit (A i).det) : IntegralGauge p d := by
  let B (i : I) (b : Bool) := if b then A i else (A i)⁻¹
  refine ⟨fun x => (integers p).subtype (B x.1 x.2.1 x.2.2.1 x.2.2.2),?_,?_⟩
  · intro i b
    have hB : B i b * B i (!b) = 1 := by
      cases b
      · exact Matrix.nonsing_inv_mul _ (h i)
      · exact Matrix.mul_nonsing_inv _ (h i)
    change (integers p).subtype.mapMatrix (B i b) *
      (integers p).subtype.mapMatrix (B i (!b)) = 1
    rw [← map_mul,hB,map_one]
  · intro x
    exact (integral_iff p _).mp (B x.1 x.2.1 x.2.2.1 x.2.2.2).property

namespace Placement
variable (B : Placement d s t j F)

def distribute (L : F.Family (integers p)) :
    ∀ i, Matrix (Fin (d i)) (Fin (d i)) (integers p) :=
  Equiv.piCongr B.color
    (fun c => Matrix.reindex (finCongr (B.dim c)) (finCongr (B.dim c))) L

theorem distribute_entry (L : F.Family (integers p)) (c : Fin F.factors)
    (x y : Fin (F.rank c)) :
    B.distribute p L (B.color c) (finCongr (B.dim c) x) (finCongr (B.dim c) y)
      = L c x y := by
  rw [distribute,Equiv.piCongr_apply_apply]
  simp

def grid (x : F.Cell) : Set (PadicAlgCl p) :=
  Set.range fun k : ℕ =>
    (if x.2.1 = x.2.2 then 1 else 0 : PadicAlgCl p) + (p : PadicAlgCl p) * k

theorem grid_infinite (x : F.Cell) : (grid p x).Infinite := by
  apply Set.infinite_range_of_injective
  intro i j h
  exact Nat.cast_injective (R := PadicAlgCl p)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_left_cancel h))

theorem grid_gauge (x : F.Cell → PadicAlgCl p) (h : x ∈ Set.pi .univ (grid p)) :
    ∃ g : IntegralGauge p d, B.actionAt g true = F.array x := by
  choose k hk using fun i => (h i (Set.mem_univ i))
  let A := F.array fun i => (k i : integers p)
  let M := fun i => 1 + (p : integers p) • B.distribute p A i
  refine ⟨gaugeOf p M (fun i => grid_det p _),?_⟩
  funext c
  ext u v
  change (integers p).subtype
    (M (B.color c) (finCongr (B.dim c) u) (finCongr (B.dim c) v)) = x ⟨c,u,v⟩
  simp only [M,Matrix.add_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,Matrix.smul_apply,
    distribute_entry,smul_eq_mul,map_add,map_mul,map_natCast,apply_ite (integers p).subtype,
    map_one,map_zero,A,Frame.array,Matrix.of_apply]
  exact hk ⟨c,u,v⟩

end Placement
end Orbit
end LeanK6.IntegralTensors
