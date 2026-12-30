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

public import LeanK6.Moduli.RootStacks.Fibers.Velocity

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
open TrivSqZeroExt

variable {d : Data m R} {A B : Distance m} {l : Option (Fin m)}
variable {p q : Infinitesimal d}

def point {d : Data m R} (z : Moving d) : Curve d :=
  Quotient.mk (classes d) z

theorem point_eq {x y : Moving d} : point x = point y ↔ x.Same y :=
  Quotient.eq

def baseChange (d : Data m R) (f : R →+* S) : Curve d → Curve (d.push f) :=
  Quotient.map (fun z => z.push f) (fun _ _ h => Same.push h f)

theorem marked_pull (d : Data m R) (f : R →+* S) (k : Option (Fin m)) :
    baseChange d f (point (marked d k)) = point (marked (d.push f) k) :=
  congrArg point (push_marked d k f)

theorem marks_distinct [Nontrivial R] (hm : 2 ≤ m) (d : Data m R) :
    Function.Injective (fun k => point (marked d k)) :=
  fun _ _ e => disjoint hm d (point_eq.mp e)

def center (d : Data m R) : Curve (overDual d) → Curve d :=
  baseChange (overDual d) (fstHom R R R).toRingHom

abbrev Tangent (d : Data m R) (l : Option (Fin m)) :=
  { z : Curve (overDual d) // center d z = point (marked d l) }

theorem center_eq : center d (point p) = point (marked d l) ↔ p.Germ l :=
  point_eq (x:=reduction p) (y:=marked d l)

namespace At

variable (h : At d l A)

def parametrize (u : R) : Tangent d l :=
  ⟨point (h.lifts u).choose,center_eq.mpr ((h.lifts u).choose_spec.germ h)⟩

theorem parametrize_eq (c : p.Coordinate l A u) : (h.parametrize u).val = point p :=
  point_eq.mpr ((h.lifts u).choose_spec.same_point c h)

theorem bijective : Function.Bijective h.parametrize := by
  constructor
  · intro u v e
    have s : (h.lifts u).choose.Same (h.lifts v).choose :=
      point_eq.mp (congrArg Subtype.val e)
    exact ((h.lifts u).choose_spec.respects s).unique (h.lifts v).choose_spec
  rintro ⟨z,hz⟩
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  obtain ⟨u,c⟩ := (center_eq (p:=p) |>.mp hz).exists_coordinate h
  exact ⟨u,Subtype.ext (h.parametrize_eq c)⟩

def frame : R ≃ Tangent d l :=
  Equiv.ofBijective h.parametrize h.bijective

def compare (g : At d l B) : R ≃ R :=
  h.frame.trans g.frame.symm

theorem compare_eq (g : At d l B)
    (c : p.Coordinate l A u) (r : p.Coordinate l B v) : h.compare g u = v := by
  apply g.frame.injective
  change g.frame (g.frame.symm _) = _
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext ((h.parametrize_eq c).trans (g.parametrize_eq r).symm)

end At

theorem inl_inr (a b : R) : inl a * (inr b : DualNumber R) = inr (a*b) := by
  simp only [inl_mul_inr,smul_eq_mul]

theorem finite_change (h : Input d i A) (g : Input d i B)
    (c : p.Coordinate (some i) A u) :
    p.Coordinate (some i) B (d.slope A B * u) := by
  have l := At.covers (l:=some i) h g
  change p.AffineAt _ _ (inl _ + inr u) at c
  rw [← dual_read_eq h.finite] at c
  have y := transport_increment (dual_contains l) (dual_reaches h.finite) c
  rw [dual_read_eq g.finite,dual_slope l,inl_inr] at y
  exact y

theorem infinite_change (h : Output d A) (c : p.Coordinate none A u) :
    p.Coordinate none B (d.slope B A * u) := by
  have y := reciprocal_change (dual_contains (h.contains B)) (w:=inr u) (p:=p) c
    (by rw [pow_two,inr_mul_inr])
  rw [dual_slope (h.contains B),inl_inr] at y
  exact y

theorem At.compare_input (h : At d (some i) A) (g : At d (some i) B) (u : R) :
    h.compare g u = d.slope A B * u := by
  obtain ⟨p,e⟩ := h.lifts u
  exact h.compare_eq g e (finite_change h g e)

theorem At.compare_output (h : At d none A) (g : At d none B) (u : R) :
    h.compare g u = d.slope B A * u := by
  obtain ⟨p,e⟩ := h.lifts u
  exact h.compare_eq g e (infinite_change h e)

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
