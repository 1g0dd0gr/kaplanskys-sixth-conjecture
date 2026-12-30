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
open Finset Topology Filter

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d e : Data m R}

namespace Moving
variable (p : Moving d)

theorem flip_scale (ha : a ≠ j) :
    ∃ z : Rˣ, p.num j a = z.val * (p.den a j - p.num a j) ∧
      p.den j a = z.val * p.den a j := by
  have hc : IsCoprime (p.den a j - p.num a j) (p.den a j) := by
    obtain ⟨x,y,h⟩ := p.coprime ha
    exact ⟨-x,x+y,by linear_combination h⟩
  exact proportional hc (p.coprime ha.symm) (p.swap ha)

theorem triangle_of_reads (hk : k ≠ j) (g : k ≠ a) (ha : a ≠ j)
    (r : d.Reads k a j u) :
    p.num k j * ((p.num a j - p.den a j) * (p.num k a - p.den k a)) =
      p.num a j * p.num k a * (p.num k j - p.den k j) := by
  have h₁ := p.project hk g r
  have h₂ := p.change hk ha r (Reads.one d hk)
  linear_combination (p.den a j - p.num a j) * h₁ - p.num k a * h₂

theorem triangle (hk : k ≠ j) (g : k ≠ a) (ha : a ≠ j) :
    p.num k j * ((p.num a j - p.den a j) * (p.num k a - p.den k a)) =
      p.num a j * p.num k a * (p.num k j - p.den k j) := by
  obtain ⟨b,c,l⟩ := d.coprime k a j
  apply Reads.separate (b * d.num k a j)
  intro A _ f h
  simp only [map_mul,map_sub]
  rcases h with h|h
  · rw [map_mul] at h
    obtain ⟨t,w⟩ := Reads.inverse (d:=d.push f) hk g (isUnit_of_mul_isUnit_right h)
    have h₁ := (p.push f).triangle_of_reads g hk ha.symm w
    change (p.push f).num k j *
        (((p.push f).num a j - (p.push f).den a j) *
         ((p.push f).num k a - (p.push f).den k a)) =
      (p.push f).num a j * (p.push f).num k a *
        ((p.push f).num k j - (p.push f).den k j)
    obtain ⟨z,hz,hd⟩ := (p.push f).flip_scale ha
    rw [hz,hd] at h₁
    apply z.isUnit.mul_right_inj.mp
    linear_combination h₁
  · rw [show 1 - f (b * d.num k a j) = f c * f (d.den k a j) from
        sub_eq_iff_eq_add'.mpr (by rw [← map_mul,← map_add,l,map_one])] at h
    obtain ⟨t,w⟩ := Reads.of_unit (d:=d.push f) (i:=k) (k:=a) (j:=j)
      (isUnit_of_mul_isUnit_right h)
    exact (p.push f).triangle_of_reads hk g ha w

end Moving
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
