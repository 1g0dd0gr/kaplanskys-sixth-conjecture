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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverFractions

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

variable {l : U →ₐ[K] W} {r : V →ₐ[K] W} {x : U} {y : V}
    (hf : f.coeff 0 ≠ 0) (hg : g.coeff 0 ≠ 0)
    (co : IsCoprime f g.reverse) (h : l x * r y = 1)
    (hx : LineChart x f) (hy : LineChart y g) (hw : LineChart (l x) (X * f * g.reverse))

theorem denominator_unit (h : l x * r y = 1) (hy : LineChart y g) :
    IsUnit (aeval (l x) (X * g.reverse)) := by
  have u : IsUnit (l x) := isUnit_iff_exists_inv.mpr ⟨_,h⟩
  have a := denominator_eval h g 1
  rw [pow_one,pow_one] at a
  rw [a]
  exact (hy.image_unit r).mul (u.pow _)

theorem shared_scalar {w z : W}
    (hi : Function.Injective (aeval (R:=K) z)) (hH : H ≠ 0) (hU : IsUnit (aeval z H))
    (hc : IsCoprime f H) {n m : ℕ}
    (a : w * aeval z f ^ n = aeval z P)
    (b : w * aeval z H ^ m = aeval z Q) (e : Q.natDegree ≤ (H ^ m).natDegree) :
    ∃ c : K, w = algebraMap K W c := by
  have k : Q * f ^ n = P * H ^ m := by
    apply hi
    rw [map_mul,map_mul,map_pow,map_pow,← a,← b]
    ring
  have c : IsCoprime (H ^ m) (f ^ n) := hc.symm.pow
  have d : H ^ m ∣ Q := c.dvd_of_dvd_mul_right (k.symm ▸ dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := constant_quotient (pow_ne_zero _ hH) e d
  refine ⟨u,(hU.pow m).mul_left_inj.mp ?_⟩
  rw [b,hu,map_mul,map_pow,aeval_C]

include hf hg co h hx hy hw in
theorem constants (u : U) (v : V) (e : l u = r v) :
    ∃ a : K, u = algebraMap K U a ∧ v = algebraMap K V a := by
  have hi := hw.injective (mul_ne_zero (mul_ne_zero X_ne_zero (nonzero hf))
    (mt reverse_eq_zero.mp (nonzero hg)))
  obtain ⟨n,p,a⟩ := hx.clear u
  obtain ⟨m,q,d,b⟩ := right_clear h hg hy v
  rw [← e] at b
  obtain ⟨c,t⟩ := shared_scalar hi (denominator_nonzero hg) (denominator_unit h hy)
    (denominator_coprime hf co) (LineChart.image l a) b d
  exact ⟨c,hx.map_injective l hi (t.trans (l.commutes c).symm),
    hy.map_injective r (injective_inverse h hi) (e.symm.trans (t.trans (r.commutes c).symm))⟩

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
