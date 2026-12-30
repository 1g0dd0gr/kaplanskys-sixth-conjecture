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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverCover
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

open Polynomial

variable {K U V W : Type} [Field K] [CommRing U] [CommRing V] [CommRing W]
    [Algebra K U] [Algebra K V] [Algebra K W]

namespace LineCover
variable {f g H P Q : K[X]}

theorem nonzero (h : f.coeff 0 ≠ 0) : f ≠ 0 :=
  fun e => h (by rw [e,coeff_zero])

theorem denominator_coprime (hf : f.coeff 0 ≠ 0) (h : IsCoprime f g.reverse) :
    IsCoprime f (X * g.reverse) := by
  have a : IsCoprime X f := (prime_X (R:=K)).coprime_iff_not_dvd.mpr (mt X_dvd_iff.mp hf)
  exact a.symm.mul_right h

theorem denominator_nonzero (hg : g.coeff 0 ≠ 0) : X * g.reverse ≠ 0 :=
  mul_ne_zero X_ne_zero (mt reverse_eq_zero.mp (nonzero hg))

theorem denominator_degree (hg : g.coeff 0 ≠ 0) :
    (X * g.reverse).natDegree = g.natDegree + 1 := by
  rw [natDegree_mul X_ne_zero (mt reverse_eq_zero.mp (nonzero hg)),natDegree_X,reverse_natDegree,
    natTrailingDegree_eq_zero.mpr (.inr hg),Nat.sub_zero,Nat.add_comm]

theorem constant_quotient (hH : H ≠ 0) (hQ : Q.natDegree ≤ H.natDegree) (e : H ∣ Q) :
    ∃ a : K, Q = C a * H := by
  obtain ⟨p,rfl⟩ := e
  by_cases hp : p = 0
  · exact ⟨0,by simp [hp]⟩
  rw [natDegree_mul hH hp] at hQ
  have z : p.natDegree = 0 := by omega
  exact ⟨p.coeff 0,by rw [← eq_C_of_natDegree_eq_zero z,mul_comm]⟩

theorem partial_fractions (h : IsCoprime f H) (hH : H ≠ 0) (p : K[X]) :
    ∃ u v : K[X], v.natDegree ≤ H.natDegree ∧ v * f = u * H + p := by
  obtain ⟨a,b,k⟩ := h
  let c := p * a
  refine ⟨-(p * b + c / H * f),c % H,
    natDegree_le_natDegree (degree_mod_lt c hH).le,?_⟩
  calc
    c % H * f = (c - H * (c / H)) * f := by
      rw [eq_sub_of_add_eq' (EuclideanDomain.div_add_mod c H)]
    _ = -(p * b + c / H * f) * H + p * (a * f + b * H) := by unfold c; ring
    _ = _ := by rw [k,mul_one]

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
