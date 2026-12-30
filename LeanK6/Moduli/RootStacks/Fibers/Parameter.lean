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

public import LeanK6.Moduli.RootStacks.Fibers.LocalEquation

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
namespace Seam
open Polynomial
open scoped nonZeroDivisors

theorem regular_one_sub (r : R) : 1 - Polynomial.C r * X ∈ R[X]⁰ := by
  apply Polynomial.mem_nonZeroDivisors_iff.mpr
  intro a e
  rw [← Polynomial.C_mul'] at e
  simpa using congrArg Polynomial.constantCoeff e

theorem generic_pair (t : R) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x y : S),
      Function.Injective f ∧ x*y = f t ∧
        (∀ v, IsUnit (1 - f v * x)) ∧ (∀ u, IsUnit (1 - f u * y)) := by
  let S := Localization (nonZeroDivisors R[X])
  let g := algebraMap R[X] S
  let f : R →+* S := g.comp Polynomial.C
  let x : S := g X
  have h : IsUnit x := IsLocalization.map_units (M := nonZeroDivisors R[X])
    S ⟨X,monic_X.mem_nonZeroDivisors⟩
  let y := f t * (↑h.unit⁻¹ : S)
  have e : x*y = f t := by dsimp [y]; rw [mul_left_comm,h.mul_val_inv,mul_one]
  have hg : Function.Injective g := IsLocalization.injective S (le_of_eq rfl)
  refine ⟨S,inferInstance,f,x,y,hg.comp Polynomial.C_injective,e,?_,?_⟩
  · intro v
    have l : IsUnit (g (1 - Polynomial.C v * X)) :=
      IsLocalization.map_units (M:=nonZeroDivisors R[X]) S ⟨_,regular_one_sub v⟩
    rw [map_sub,map_one,map_mul] at l
    exact l
  intro u
  apply isUnit_of_mul_isUnit_right (x:=x)
  rw [mul_sub,mul_one,mul_left_comm x (f u),e,← map_mul]
  have l : IsUnit (g (X - Polynomial.C (u*t))) :=
    IsLocalization.map_units (M:=nonZeroDivisors R[X]) S
      ⟨_,(monic_X_sub_C (u*t)).mem_nonZeroDivisors⟩
  rw [map_sub] at l
  exact l

variable {d : Data m R} (C : Seam d)

def pull (f : R →+* S) : Seam (d.push f) where
  side := C.side
  i := C.i
  j := C.j
  k := C.k
  ij := C.ij
  ik := C.ik
  first := C.first
  second := C.second
  other := C.other
  lower _ e := reads ((C.lower e).push f).unit
  upper _ e := reads ((C.upper e).push f).unit
  parameter := reads (C.parameter.push f).unit

theorem pull_t (f : R →+* S) : (C.pull f).t = f C.t :=
  (C.parameter.push f).read_eq

def Parameter (r : R) : Prop :=
  ∀ (S : Type) [CommRing S] (f : R →+* S) (x y : S),
    (∀ ⦃b⦄, b ∉ C.side → IsUnit (1 - f (C.invHigh b) * x)) →
    (∀ ⦃a⦄, a ∈ C.side → IsUnit (1 - f (C.low a) * y)) →
    ((∃! w : Curve (d.push f), ∃ p : Moving (d.push f), Moving.point p = w ∧
      p.AffineAt C.i C.k x ∧ p.ReciprocalAt C.i C.j y) ↔ x*y = f r)

theorem parameter_spec : C.Parameter C.t := by
  intro S _ f x y hx hy
  rw [← C.pull_t]
  apply (C.pull f).local_equation
  · intro b e
    have l : (C.pull f).invHigh b = f (C.invHigh b) := ((C.upper e).push f).read_eq
    rw [l]
    exact hx e
  intro a e
  have l : (C.pull f).low a = f (C.low a) := ((C.lower e).push f).read_eq
  rw [l]
  exact hy e

theorem parameter_unique : ∃! r, C.Parameter r := by
  refine ⟨C.t,C.parameter_spec,?_⟩
  intro r h
  obtain ⟨S,_,f,x,y,hf,e,hx,hy⟩ := generic_pair C.t
  apply hf
  have g := (C.parameter_spec S f x y (fun b _ => hx _) (fun a _ => hy _)).mpr e
  exact ((h S f x y (fun b _ => hx _) (fun a _ => hy _)).mp g).symm.trans e

def smoothing : R := C.parameter_unique.exists.choose

theorem smoothing_eq : C.smoothing = C.t :=
  C.parameter_unique.unique C.parameter_unique.exists.choose_spec C.parameter_spec

end Seam
end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
