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

public import LeanK6.Moduli.UniversalCurve.Representability.Formulas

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


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

open Data.Moving

def coordinate {q : Data m R} (p : Data.Moving q) (h : i ≠ j) : Homogeneous R :=
  ⟨p.num i j,p.den i j,p.coprime h⟩

def eval {q : Data m R} (h : i ≠ j) : Data.Curve q → PLine R :=
  Quotient.map (fun p => coordinate p h) (by
    intro x y e
    exact (show x.Same y from e) h)

theorem eval_point {q : Data m R} (p : Data.Moving q) (h : i ≠ j) :
    eval h (point p) = PLine.mk (coordinate p h) := rfl

theorem ext {q : Data m R} {u v : Data.Curve q}
    (e : ∀ {i j : Fin m} (h : i ≠ j), eval h u = eval h v) : u = v := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep u
  obtain ⟨r,rfl⟩ := Quotient.exists_rep v
  exact point_eq.mpr (fun _ _ h => PLine.eq.mp (e h))

theorem eval_map {q : Data m R} (g : R →+* S) (u : Data.Curve q) (h : i ≠ j) :
    eval h (baseChange q g u) = PLine.map g (eval h u) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep u
  rfl

variable (V : Vtx d)

theorem respects {p q : Homogeneous R} (e : p.Agree q) :
    (parametrization d f V p).Same (parametrization d f V q) := by
  intro i j h
  change (raw d f V p i j).1 * (raw d f V q i j).2 =
    (raw d f V q i j).1 * (raw d f V p i j).2
  by_cases l : V.val = domain d i j
  · rw [raw_self d f V p l,raw_self d f V q l]
    simp only [add_mul,mul_assoc]
    rw [show p.num * q.den = q.num * p.den from e,mul_comm p.den]
  · simp only [raw,ite_eq_right l]

def trace : PLine R → Data.Curve (d.push f) :=
  Quotient.map (parametrization d f V) (fun _ _ e => respects d f V e)

def position : Data.Curve (d.push f) → PLine R := eval (anchors V).ne

theorem at_parameter (z : PLine R) : position d f V (trace d f V z) = z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  change (raw d f V p (first V) (second V)).1 * p.den =
    p.num * (raw d f V p (first V) (second V)).2
  rw [raw_coordinate]

def component : PLine R ↪ Data.Curve (d.push f) :=
  ⟨trace d f V, Function.LeftInverse.injective (at_parameter d f V)⟩

theorem at_component (z : PLine R) :
    position d f V (component d f V z) = z := at_parameter d f V z

theorem component_mk (p : Homogeneous R) :
    component d f V (PLine.mk p) = point (parametrization d f V p) := rfl

theorem component_map (g : R →+* S) (z : PLine R) :
    baseChange (d.push f) g (component d f V z) =
      component d (g.comp f) V (PLine.map g z) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply point_eq.mpr
  intro i j h
  change g (raw d f V p i j).1 * (raw d (g.comp f) V (p.push g) i j).2 =
    (raw d (g.comp f) V (p.push g) i j).1 * g (raw d f V p i j).2
  unfold raw
  split_ifs <;> simp only [Homogeneous.push,RingHom.comp_apply,map_add,map_mul,map_sub,
    map_one,map_zero]

theorem eval_outside (z : PLine R) (h : i ≠ j) (l : ¬ V.val ⊆ domain d i j) :
    eval h (component d f V z) = PLine.infinity := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  apply Homogeneous.agree_infinity _ |>.mpr
  change (raw d f V p i j).2 = 0
  rw [raw_out d f V p l]

theorem eval_strict (z : PLine R) (h : i ≠ j) (l : V.val ⊂ domain d i j) :
    eval h (component d f V z) = PLine.affine (f (screen d i j (first V))) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  apply Homogeneous.agree_affine _ _ |>.mpr
  change (raw d f V p i j).1 = _ * (raw d f V p i j).2
  rw [raw_inside d f V p l]
  exact (mul_one _).symm

theorem eval_at_infty (h : i ≠ j) (e : V.val = domain d i j) :
    eval h (component d f V PLine.infinity) = PLine.infinity := by
  apply PLine.eq.mpr
  apply Homogeneous.agree_infinity _ |>.mpr
  change (raw d f V Homogeneous.infinity i j).2 = 0
  rw [raw_self d f V _ e]
  rfl

theorem eval_at_affine (h : i ≠ j) (l : V.val ⊆ domain d i j) (u : R) :
    eval h (component d f V (PLine.affine u)) =
      PLine.affine (f (screen d i j (first V)) +
        (f (screen d i j (second V)) - f (screen d i j (first V))) * u) := by
  by_cases e : V.val = domain d i j
  · apply PLine.eq.mpr
    apply Homogeneous.agree_affine _ _ |>.mpr
    change (raw d f V (Homogeneous.affine u) i j).1 =
      _ * (raw d f V (Homogeneous.affine u) i j).2
    rw [raw_self d f V _ e]
    simp only [Homogeneous.affine,mul_one]
  have r := ssubset_of_subset_of_ne l e
  rw [eval_strict d f V _ h r,collapse d V h r (anchors V).right,
    sub_self,zero_mul,add_zero]

theorem eval_at_label (h : i ≠ j) (l : V.val ⊆ domain d i j) (hk : k ∈ V.val) :
    eval h (component d f V (PLine.affine (f (axisValue d V k)))) =
      PLine.affine (f (screen d i j k)) := by
  rw [eval_at_affine d f V h l,reexpress d V h l hk,map_add,map_mul,map_sub]

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
