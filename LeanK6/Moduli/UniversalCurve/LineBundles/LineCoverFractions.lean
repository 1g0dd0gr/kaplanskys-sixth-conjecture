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

public import LeanK6.Moduli.UniversalCurve.LineBundles.LineCoverReflect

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

theorem bounded (f g : K[X]) (n : ℕ) :
    (f * g ^ f.natDegree).natDegree ≤ (n + f.natDegree) * (g.natDegree + 1) := by
  apply natDegree_mul_le.trans
  rw [natDegree_pow,add_mul,mul_add f.natDegree,mul_one]
  omega

theorem right_clear (h : l x * r y = 1) (hg : g.coeff 0 ≠ 0) (hy : LineChart y g) (v : V) :
    ∃ (n : ℕ) (p : K[X]), p.natDegree ≤ ((X * g.reverse) ^ n).natDegree ∧
      r v * aeval (l x) (X * g.reverse) ^ n = aeval (l x) p := by
  obtain ⟨n,p,hp⟩ := hy.clear v
  let q := p * g ^ p.natDegree
  let m := n + p.natDegree
  let N := m * (g.natDegree + 1)
  have a : v * aeval y g ^ m = aeval y q := by
    unfold m q
    rw [pow_add,← mul_assoc,hp,map_mul,map_pow]
  have b : q.natDegree ≤ N := bounded p g n
  refine ⟨m,q.reflect N,?_,convert_right h b _ (LineChart.image r a)⟩
  rw [natDegree_pow, denominator_degree hg]
  exact natDegree_reflect_le.trans (max_le le_rfl b)

theorem right_fraction (h : l x * r y = 1) (hg : g.coeff 0 ≠ 0) (hy : LineChart y g)
    {n : ℕ} {p : K[X]} (e : p.natDegree ≤ ((X * g.reverse) ^ n).natDegree) :
    ∃ v : V, r v * aeval (l x) (X * g.reverse) ^ n = aeval (l x) p := by
  rw [natDegree_pow, denominator_degree hg] at e
  let N := n * (g.natDegree + 1)
  let q := p.reflect N
  have b : q.natDegree ≤ N := natDegree_reflect_le.trans (max_le le_rfl e)
  obtain ⟨v,hv⟩ := hy.fraction n q
  refine ⟨v,?_⟩
  have a := convert_right h b _ (LineChart.image r hv)
  exact a.trans (congrArg (aeval (l x)) reflect_reflect)

theorem overlap_clear (hw : LineChart (l x) (X * f * g.reverse)) (w : W) :
    ∃ (n : ℕ) (p : K[X]),
      w * (aeval (l x) f ^ n * aeval (l x) (X * g.reverse) ^ n) = aeval (l x) p := by
  obtain ⟨n,p,e⟩ := hw.clear w
  refine ⟨n,p,?_⟩
  rw [← mul_pow,← map_mul,← mul_assoc,mul_comm f X]
  exact e

end LineCover

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
