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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverConstants
public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverCharts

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

include hf hg co h hx hy hw in
theorem coboundary (w : W) : ∃ u v, r v = l u + w := by
  let H := X * g.reverse
  let t := aeval (R:=K) (l x)
  obtain ⟨n,p,e⟩ := overlap_clear hw w
  have k : IsCoprime (f ^ n) (H ^ n) := (denominator_coprime hf co).pow
  obtain ⟨a,b,d,v⟩ := partial_fractions k (pow_ne_zero _ (denominator_nonzero hg)) p
  obtain ⟨u,hu⟩ := hx.fraction n a
  obtain ⟨z,hz⟩ := right_fraction h hg hy d
  have y₁ : l u * t f ^ n = t a := LineChart.image l hu
  have y₂ : r z * t H ^ n = t b := hz
  have y₃ : w * (t f ^ n * t H ^ n) = t p := e
  have v' : t b * t f ^ n = t a * t H ^ n + t p := by
    rw [← map_pow,← map_mul,v,map_add,map_mul,map_pow]
  have unit : IsUnit (t f ^ n * t H ^ n) :=
    ((hx.image_unit l).pow n).mul ((denominator_unit h hy).pow n)
  refine ⟨u,z,unit.mul_left_inj.mp ?_⟩
  calc
    r z * (t f ^ n * t H ^ n) = r z * t H ^ n * t f ^ n := by ring
    _ = t a * t H ^ n + t p := by rw [y₂,v']
    _ = (l u + w) * (t f ^ n * t H ^ n) := by rw [add_mul,y₃,← mul_assoc,y₁]

theorem acyclic (cover : LineCover l r) : Acyclic l r := by
  obtain ⟨x,y,f,g,hf,hg,co,h,hx,hy,hw⟩ := cover
  exact ⟨constants hf hg co h hx hy hw,coboundary hf hg co h hx hy hw⟩

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
