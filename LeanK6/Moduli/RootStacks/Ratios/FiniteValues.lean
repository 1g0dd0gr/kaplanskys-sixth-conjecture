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

public import LeanK6.Moduli.RootStacks.Ratios.Projective

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

variable {d e : Data m R}

def Reads (d : Data m R) (i k j : Fin m) (u : R) : Prop :=
  d.num i k j = u * d.den i k j

namespace Reads

theorem unit (h : d.Reads i k j u) : IsUnit (d.den i k j) := by
  obtain ⟨x,y,l⟩ := d.coprime i k j
  rw [h,← mul_assoc,← add_mul] at l
  exact IsUnit.of_mul_eq_one_right _ l

theorem of_unit (h : IsUnit (d.den i k j)) : ∃ u : R, d.Reads i k j u :=
  ⟨d.num i k j * (↑h.unit⁻¹ : R),by rw [Reads,mul_assoc,h.val_inv_mul,mul_one]⟩

theorem unique (h : d.Reads i k j u) (g : d.Reads i k j v) : u = v :=
  h.unit.mul_left_inj.mp (h.symm.trans g)

theorem push (h : d.Reads i k j u) (f : R →+* S) : (d.push f).Reads i k j (f u) := by
  change f (d.num i k j) = f u * f (d.den i k j)
  rw [h,map_mul]

theorem transfer (h : d.Reads i k j u) (g : d.Rel e) : e.Reads i k j u := by
  obtain ⟨z,n,t⟩ := g.scale i k j
  rw [Reads,n,t,h]; ring

theorem zero (d : Data m R) (i j : Fin m) : d.Reads i i j 0 := by rw [Reads,d.zero,zero_mul]

theorem one (d : Data m R) (h : i ≠ j) : d.Reads i j j 1 := by rw [Reads,d.one h,one_mul]

theorem flip (h : d.Reads i k j u) (g : i ≠ j) : d.Reads j k i (1-u) := by
  apply h.unit.mul_left_inj.mp
  rw [← d.flip g,h]; ring

theorem mul (ha : d.Reads i a j u) (hk : d.Reads i k a w) (h : i ≠ j) (g : i ≠ a) :
    d.Reads i k j (u*w) := by
  apply hk.unit.mul_left_inj.mp
  apply ha.unit.mul_left_inj.mp
  rw [mul_right_comm,d.chain h g,ha,hk]; ring

theorem div (ha : d.Reads i a j u) (hk : d.Reads i k j v) (h : i ≠ j) (g : i ≠ a)
    {z : R} (e : z * u = 1) : d.Reads i k a (z*v) := by
  apply hk.unit.mul_left_inj.mp
  apply ha.unit.mul_left_inj.mp
  calc
    _ = z * (u * d.den i a j * d.num i k a * d.den i k j) := by
      rw [← mul_assoc,← mul_assoc,← mul_assoc,e,one_mul]; ring
    _ = _ := by rw [← ha,← d.chain h g,hk]; ring

theorem inverse (h : i ≠ j) (g : i ≠ k) (e : IsUnit (d.num i k j)) :
    ∃ u, d.Reads i j k u := by
  refine ⟨(↑e.unit⁻¹ : R) * d.den i k j,?_⟩
  apply e.mul_right_inj.mp
  rw [d.reciprocal h g,← mul_assoc,← mul_assoc,e.mul_val_inv,one_mul]

theorem separate (u : R) (x y : R)
    (h : ∀ (A : Type) [CommRing A] (f : R →+* A), IsUnit (f u) ∨ IsUnit (1 - f u) → f x = f y) :
    x = y := by
  have hx := h (Localization.Away u) (algebraMap R _) (Or.inl
    (IsLocalization.Away.algebraMap_isUnit u))
  have hy := h (Localization.Away (1-u)) (algebraMap R _) (Or.inr (by
    rw [← map_one (algebraMap R (Localization.Away (1-u))),← map_sub]
    exact IsLocalization.Away.algebraMap_isUnit (1-u)))
  obtain ⟨⟨_,⟨m,rfl⟩⟩,hx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers u) _).mp hx
  obtain ⟨⟨_,⟨n,rfl⟩⟩,hy⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (1-u)) _).mp hy
  change u^m * x = u^m * y at hx
  change (1-u)^n * x = (1-u)^n * y at hy
  have g : IsCoprime u (1-u) := ⟨1,1,by ring⟩
  obtain ⟨a,b,l⟩ := g.pow (m:=m) (n:=n)
  calc
    _ = (a * u^m + b * (1-u)^n) * x := by rw [l,one_mul]
    _ = (a * u^m + b * (1-u)^n) * y := by
      rw [add_mul,mul_assoc,mul_assoc b,hx,hy,← mul_assoc,← mul_assoc b,← add_mul]
    _ = _ := by rw [l,one_mul]

end Reads
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
