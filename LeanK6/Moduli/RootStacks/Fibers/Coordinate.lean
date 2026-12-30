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

public import LeanK6.Moduli.RootStacks.Fibers.Incidence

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

variable {d : Data m R} (p : Moving d)

theorem eliminate {a b x y s t : R} (h : IsCoprime a b)
    (hx : x * b = y * a) (hs : a * s = t * b) : x * s = y * t := by
  obtain ⟨r,u,l⟩ := h
  linear_combination (u*s + r*t) * hx + (r*x + u*y) * hs - (x*s - y*t) * l

theorem project (h : i ≠ j) (g : i ≠ a) (r : d.Reads i a j u) :
    p.num i j * p.den i a = (u * p.den i j) * p.num i a := by
  apply r.unit.mul_left_inj.mp
  rw [mul_right_comm,incidence _ h g,r]
  ring

theorem change_unit (h : i ≠ j) (g : a ≠ b)
    (ha : d.Reads i a j u) (hb : d.Reads i b j v) (e : IsUnit u) :
    p.num i j * p.den a b = (u * p.den a b + (v - u) * p.num a b) * p.den i j := by
  rcases subsingleton_or_nontrivial R with l|l
  · exact Subsingleton.elim _ _
  have f : i ≠ a := by
    rintro rfl
    exact e.ne_zero (ha.unique (Reads.zero d i j))
  let t := (↑e.unit⁻¹ : R)
  have ht : t * u = 1 := e.val_inv_mul
  have r := (ha.div hb h f ht).flip f
  have e₁ : p.num a i * p.den a b = ((1 - t*v) * p.num a b) * p.den a i :=
    (p.project f.symm g r).trans (by ring)
  have e₂ := eliminate (p.coprime f.symm)
    ((p.swap f).trans (mul_comm _ _)) e₁
  have e₃ : p.num i a * p.den a b = (p.den a b - (1 - t*v) * p.num a b) * p.den i a := by
    linear_combination -e₂
  have e₄ := eliminate (p.coprime f) (p.project h f ha) e₃
  rw [e₄]
  linear_combination v*p.num a b*p.den i j*ht

theorem change (h : i ≠ j) (g : a ≠ b)
    (ha : d.Reads i a j u) (hb : d.Reads i b j v) :
    p.num i j * p.den a b = (u * p.den a b + (v - u) * p.num a b) * p.den i j := by
  apply Reads.separate u
  intro Z _ f l
  simp only [map_mul,map_add,map_sub]
  rcases l with s|s
  · exact (p.push f).change_unit h g (ha.push f) (hb.push f) s
  have r := (p.push f).change_unit h.symm g ((ha.push f).flip h) ((hb.push f).flip h) s
  have t := eliminate ((p.push f).coprime h.symm)
    (((p.push f).swap h).trans (mul_comm _ _)) r
  simp only [push] at t
  linear_combination -t

theorem affine (h : i ≠ j) (g : a ≠ b)
    (ha : d.Reads i a j u) (hb : d.Reads i b j v) (hz : p.AffineAt a b w) :
    p.AffineAt i j (u + (v-u)*w) := by
  apply (hz.unit g).mul_left_inj.mp
  rw [change _ h g ha hb,hz]
  ring

theorem projective (h : i ≠ j) (g : a ≠ b)
    (ha : d.Reads i a j u) (hb : d.Reads i b j v) (hz : p.ReciprocalAt i j w) :
    (1 - u*w) * p.den a b = ((v-u)*w) * p.num a b := by
  apply (hz.unit h).mul_left_inj.mp
  have l := p.change h g ha hb
  rw [hz] at l
  linear_combination l

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
