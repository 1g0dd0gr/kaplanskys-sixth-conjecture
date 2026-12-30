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

public import LeanK6.Moduli.RootStacks.Fibers.Plumbing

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

namespace Seam
variable (C : Seam d)

variable {p : Moving d}

theorem equation (h : p.AffineAt C.i C.k u) (g : p.ReciprocalAt C.i C.j v) :
    u * v = C.t := by
  have l := p.project C.ik C.ij C.parameter
  change p.num C.i C.k * p.den C.i C.j = (C.t * p.den C.i C.k) * p.num C.i C.j at l
  rw [h,g] at l
  apply (h.unit C.ik).mul_left_inj.mp
  apply (g.unit C.ij).mul_left_inj.mp
  linear_combination l

theorem high_to_outer (h : p.AffineAt C.i C.k u) (hb : b ∉ C.side) :
    p.AffineAt C.i b (C.invHigh b * u) := by
  have l := p.affine (C.outside hb) C.ik (Reads.zero d _ _) (C.upper hb) h
  rw [sub_zero,zero_add] at l
  exact l

theorem high_to_inner (h : p.AffineAt C.i C.k u)
    (ha : a ∈ C.side) (hb : b ∉ C.side) :
    C.apart a b * p.num a b = (C.invHigh b * u - C.invHigh b * (C.t * C.low a)) *
      p.den a b := by
  have t := p.change (C.outside hb) (C.separated ha hb)
    (C.cross ha hb) (Reads.one d (C.outside hb))
  have e := C.high_to_outer h hb
  rw [e] at t
  unfold apart
  apply (e.unit (C.outside hb)).mul_left_inj.mp
  linear_combination -t

variable {C}

namespace Chart

variable (z : C.Chart)

theorem determines (h : p.AffineAt C.i C.k z.x) (g : p.ReciprocalAt C.i C.j z.y) :
    p.Same z.point := by
  intro a b l
  by_cases ha : a ∈ C.side
  · simp only [point,ite_eq_left ha]
    by_cases hb : b ∈ C.side
    · simp only [diff,coeff,ite_eq_left hb,Seam.low]
      linear_combination -(p.projective C.ij l (C.lower ha) (C.lower hb) g)
    simp only [diff,coeff,ite_eq_right hb]
    linear_combination C.high_to_inner h ha hb +
      C.invHigh b * C.low a * p.den a b * z.product
  have h₁ := C.high_to_outer h ha
  have a₁ := C.outside ha
  have e : p.AffineAt a C.i (1 - C.invHigh a * z.x) := by
    apply (h₁.unit a₁).mul_left_inj.mp
    rw [← p.swap a₁,h₁]
    ring
  simp only [point,ite_eq_right ha]
  apply (e.unit a₁.symm).mul_left_inj.mp
  rw [p.incidence l a₁.symm,e]
  ring

theorem iff_point (p : Moving d) :
    p.Same z.point ↔ p.AffineAt C.i C.k z.x ∧ p.ReciprocalAt C.i C.j z.y := by
  refine ⟨fun h => ?_,fun l => z.determines l.1 l.2⟩
  constructor
  · apply (z.high.unit C.ik).mul_left_inj.mp
    rw [h C.ik,z.high]
    ring
  apply (z.low.unit C.ij).mul_right_inj.mp
  rw [h.symm C.ij,z.low]
  ring

theorem injective : Function.Injective (fun z : C.Chart => Moving.point z.point) := by
  intro z w h
  have e := (w.iff_point z.point).mp (point_eq.mp h)
  have a := z.high.unique C.ik e.1
  have b := z.low.unique C.ij e.2
  cases z
  cases w
  congr

end Chart

theorem local_equation (C : Seam d) (x y : R)
    (hx : ∀ ⦃b⦄, b ∉ C.side → IsUnit (1 - C.invHigh b * x))
    (hy : ∀ ⦃a⦄, a ∈ C.side → IsUnit (1 - C.low a * y)) :
    (∃! w : Curve d, ∃ p : Moving d, point p = w ∧
      p.AffineAt C.i C.k x ∧ p.ReciprocalAt C.i C.j y) ↔ x * y = C.t := by
  constructor
  · rintro ⟨_,⟨p,_,h,g⟩,_⟩
    exact C.equation h g
  intro e
  let z : C.Chart := ⟨x,y,e,hy,hx⟩
  refine ⟨_,⟨z.point,rfl,z.high,z.low⟩,?_⟩
  rintro w ⟨p,rfl,h,g⟩
  exact point_eq.mpr (z.determines h g)

end Seam
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
