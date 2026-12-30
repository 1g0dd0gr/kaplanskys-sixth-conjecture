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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.QuadraticNode

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models.Socle

variable {R A B L : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing L]

def Common (R : Type) [CommRing R] : Prop :=
  ∃ β : R, β ≠ 0 ∧ ∀ r : R, r ≠ 0 → r ∣ β

def Supported (f : R →+* L) : Prop :=
  ∃ u : L, u ≠ 0 ∧ ∀ r : R, r ≠ 0 → f r ∣ u

structure Fractions (φ : A →+* L) : Prop where
  clear : ∀ u : L, ∃ a s : A, IsUnit (φ s) ∧ u * φ s = φ a
  kernel : ∀ a : A, φ a = 0 → ∃ t : A, IsUnit (φ t) ∧ t * a = 0

namespace Fractions

variable {φ : B →+* L} {i : A →+* B}

theorem localization [Algebra A B] (S : Submonoid A) [IsLocalization S B] :
    Fractions (algebraMap A B) := by
  constructor
  · intro u
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj S u
    exact ⟨a,s,IsLocalization.map_units _ s,e⟩
  intro a h
  obtain ⟨t,e⟩ := IsLocalization.exists_of_eq (M:=S) (h.trans (map_zero (algebraMap A B)).symm)
  exact ⟨t,IsLocalization.map_units _ t,e.trans (mul_zero _)⟩

theorem extend (h : Fractions φ)
    (clear : ∀ b : B, ∃ a s : A, IsUnit (φ (i s)) ∧ b * i s = i a)
    (kernel : ∀ a : A, i a = 0 → ∃ t : A, IsUnit (φ (i t)) ∧ t * a = 0) :
    Fractions (φ.comp i) := by
  constructor
  · intro u
    obtain ⟨b,v,hv,e⟩ := h.clear u
    obtain ⟨a,s,hs,k⟩ := clear b
    obtain ⟨c,t,ht,l⟩ := clear v
    refine ⟨a*t,c*s,?_,?_⟩
    · rw [RingHom.comp_apply,map_mul,map_mul,← l,map_mul]
      exact (hv.mul ht).mul hs
    rw [RingHom.comp_apply,RingHom.comp_apply,map_mul,map_mul,map_mul,map_mul,
      ← l,← k,map_mul,map_mul,← mul_assoc,← mul_assoc,e]
    ring
  intro a ha
  obtain ⟨b,hb,k⟩ := h.kernel _ ha
  obtain ⟨c,t,ht,l⟩ := clear b
  obtain ⟨v,hv,e⟩ := kernel (c*a) (by rw [map_mul,← l,mul_right_comm,k,zero_mul])
  exact ⟨v*c,by rw [RingHom.comp_apply,map_mul,map_mul,← l,map_mul]
                exact hv.mul (hb.mul ht), (mul_assoc _ _ _).trans e⟩

theorem comp (h : Fractions φ) (g : Fractions i) : Fractions (φ.comp i) :=
  h.extend (fun b => by
    obtain ⟨a,s,u,e⟩ := g.clear b
    exact ⟨a,s,u.map φ,e⟩) (fun a z => by
    obtain ⟨t,u,e⟩ := g.kernel a z
    exact ⟨t,u.map φ,e⟩)

theorem numerator (h : Fractions φ) (f : R →+* B) (w : Supported (φ.comp f)) :
    ∃ a : B, a ≠ 0 ∧ ∀ r : R, r ≠ 0 → ∃ s : B, IsUnit (φ s) ∧ f r ∣ s * a := by
  obtain ⟨u,n,d⟩ := w
  obtain ⟨a,t,ht,e⟩ := h.clear u
  refine ⟨a,fun z => n (ht.mul_left_eq_zero.mp (e.trans (by rw [z,map_zero]))),?_⟩
  intro r nr
  obtain ⟨v,k⟩ := d r nr
  obtain ⟨b,s,hs,j⟩ := h.clear (v * φ t)
  have eq : φ (a * s - f r * b) = 0 := by
    rw [map_sub,map_mul,map_mul,← e,k,RingHom.comp_apply,← j]
    ring
  obtain ⟨c,hc,l⟩ := h.kernel _ eq
  refine ⟨c*s,by rw [map_mul]; exact hc.mul hs,c*b,?_⟩
  linear_combination l

end Fractions

end Models.Socle

end LeanK6.Divisibility.RootAlgebra.Ratios
end
