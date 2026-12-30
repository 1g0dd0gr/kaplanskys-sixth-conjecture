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

public import LeanK6.Moduli.RootStacks.Fibers.Coordinate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

namespace Moving

variable {d : Data m R}

structure Translation (d : Data m R) (k : Fin m) where
  delta : Fin m → R
  open_set : ∀ ⦃a⦄, k ≠ a → IsUnit (1 - delta a)
  compatibility : ∀ ⦃a b⦄, k ≠ a → k ≠ b →
    delta a * d.den k b a = d.num k b a * delta b

namespace Translation

variable (t : Translation d k)

theorem swap_aux (h : i ≠ j) (hi : k ≠ i) :
    d.den i k j * d.den k j i = d.num i k j * (d.den k j i - d.num k j i) :=
  eliminate (d.coprime i j k) (d.reciprocal h hi.symm).symm (d.flip hi j).symm

theorem opposite (h : i ≠ j) (hi : k ≠ i) (r : u * d.den k j i = d.num k j i * v) :
    d.num i k j * d.den j k i * u + d.num j k i * d.den i k j * v = 0 := by
  have l : d.num i k j * d.den j k i * d.num k j i +
      d.num j k i * d.den i k j * d.den k j i = 0 := by
    linear_combination d.den j k i * swap_aux (d:=d) h hi - d.den k j i * (d.flip h k)
  obtain ⟨x,y,z⟩ := d.coprime k j i
  linear_combination (x*u+y*v)*l +
    (y*d.num i k j*d.den j k i-x*d.num j k i*d.den i k j)*r -
    (d.num i k j*d.den j k i*u+d.num j k i*d.den i k j*v)*z

def point : Moving d where
  num i j := if k = i then t.delta j else d.num i k j * (1 - t.delta i)
  den i j := if k = i then 1 else d.den i k j
  coprime {i j} h := by
    by_cases g : k = i
    · simp only [ite_eq_left g]
      exact isCoprime_one_right
    simp only [ite_eq_right g]
    exact (isCoprime_mul_unit_right_left (t.open_set g) _ _).mpr (d.coprime i k j)
  swap {i j} h := by
    by_cases g : k = i
    · subst k
      simp only [ite_true,ite_eq_right h,d.one h.symm,mul_one]
      ring
    by_cases l : k = j
    · subst k
      simp only [ite_true,ite_eq_right g,d.one h,mul_one]
      ring
    simp only [ite_eq_right g,ite_eq_right l]
    linear_combination d.flip h k + opposite h g (t.compatibility g l)
  incidence {i j a} h g := by
    by_cases e : k = i
    · subst k
      simp only [ite_true,mul_one]
      exact t.compatibility h g
    simp only [ite_eq_right e]
    linear_combination (1 - t.delta i)*d.chain h g k

theorem at_origin (j : Fin m) : t.point.AffineAt k j (t.delta j) := by
  simp only [point,AffineAt,ite_true,mul_one]

theorem determined (p : Moving d) (h : ∀ ⦃j⦄, k ≠ j → p.AffineAt k j (t.delta j)) :
    p.Same t.point := by
  intro i j g
  by_cases e : k = i
  · subst k
    simp only [point,ite_true,mul_one]
    exact h g
  have a := h e
  have b : p.AffineAt i k (1 - t.delta i) := by
    apply (a.unit e).mul_left_inj.mp
    rw [← p.swap e,a]
    ring
  simp only [point,ite_eq_right e]
  apply (b.unit (Ne.symm e)).mul_left_inj.mp
  rw [p.incidence g (Ne.symm e),b]
  ring

end Translation
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
