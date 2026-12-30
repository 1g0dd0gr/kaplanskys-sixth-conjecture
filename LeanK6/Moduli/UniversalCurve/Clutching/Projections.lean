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

public import LeanK6.Moduli.UniversalCurve.Clutching.Clutch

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


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

theorem substitution {v w : Homogeneous R} (h : v.Agree w)
    {A B C D : R} (g : A * v.den * B = v.num * C * D) :
    A * w.den * B = w.num * C * D := by
  obtain ⟨u,r,s⟩ := h.scale
  rw [r,s]
  linear_combination u.val * g

theorem substituting {v w : Homogeneous R} (h : v.Agree w) {u : R}
    (g : v.num = u * v.den) : w.num = u * w.den :=
  (w.agree_affine u).mp (h.symm.trans ((v.agree_affine u).mpr g))

def Select (φ : Fin m ↪ Fin n) (z : Data n R) (d : Data m R) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ k, (datum z (φ i) (φ k) (φ j)).Agree (datum d i k j)

namespace Select
variable {d : Data m R} {φ : Fin m ↪ Fin n} (w : Select φ z d)

def project (p : Data.Moving z) : Data.Moving d where
  num i j := p.num (φ i) (φ j)
  den i j := p.den (φ i) (φ j)
  coprime e := p.coprime (φ.injective.ne e)
  swap e := p.swap (φ.injective.ne e)
  incidence {_i _j k} e g :=
    substitution (w e k) (p.incidence (φ.injective.ne e) (φ.injective.ne g))

def contract : Data.Curve z → Data.Curve d :=
  Quotient.map w.project (by
    intro p q h
    exact fun _ _ e => (show p.Same q from h) (φ.injective.ne e))

theorem contract_point (p : Data.Moving z) :
    w.contract (point p) = point (w.project p) := rfl

theorem project_eval (p : Data.Curve z) {a b : Fin m} (e : a ≠ b) :
    eval e (w.contract p) = eval (φ.injective.ne e) p := by
  obtain ⟨_,rfl⟩ := Quotient.exists_rep p
  rfl

end Select

theorem not_both (J : Join t s n a) {u v : Fin t} (e : u ≠ v) :
    ¬ (outMap J u ∈ run n a s ∧ outMap J v ∈ run n a s) := by
  rintro ⟨g,h⟩
  apply e
  simpa only [out_choice] using J.out_same g h

namespace Weld
variable (w : Weld J x y z)
include w

theorem select_left : Select (outMap J) z x := by
  intro u v e l
  have h := w.outside ((outMap J).injective.ne e) (not_both J e) (outMap J l)
  simpa only [out_choice] using h

theorem select_right : Select (inMap J) z y := by
  intro u v e l
  have h := w.inside ((inMap J).injective.ne e) (inMap_mem J u) (inMap_mem J v) (inMap_mem J l)
  simpa only [in_choice] using h

theorem duplicate_zero (e : i ≠ j) (g : ¬ (i ∈ run n a s ∧ j ∈ run n a s))
    (l : J.out k = J.out i) : z.Reads i k j 0 := by
  apply substituting (w.outside e g k).symm
  simp only [datum,l,x.zero,zero_mul]

theorem duplicate_one (e : i ≠ j) (g : ¬ (i ∈ run n a s ∧ j ∈ run n a s))
    (l : J.out k = J.out j) : z.Reads i k j 1 := by
  apply substituting (w.outside e g k).symm
  simp only [datum,l,x.one (J.out_ne e g),one_mul]

theorem eval_out (p : Data.Curve z) (e : i ≠ j)
    (g : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    eval e p = eval (J.out_ne e g) (w.select_left.contract p) := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep p
  rw [Select.project_eval]
  apply PLine.eq.mpr
  have h := q.change e ((outMap J).injective.ne (J.out_ne e g))
    (w.duplicate_zero e g (out_choice J _)) (w.duplicate_one e g (out_choice J _))
  rwa [zero_mul,sub_zero,one_mul,zero_add] at h

theorem eval_in (p : Data.Curve z) (e : i ≠ j)
    (hi : i ∈ run n a s) (hj : j ∈ run n a s) :
    eval e p = eval (J.into_ne e hi hj) (w.select_right.contract p) := by
  rw [Select.project_eval]
  generalize_proofs a
  revert a
  rw [inMap_eq J hi,inMap_eq J hj]
  intro _
  rfl

theorem recover {p q : Data.Curve z} (l : w.select_left.contract p = w.select_left.contract q)
    (r : w.select_right.contract p = w.select_right.contract q) : p = q := by
  apply Components.ext
  intro i j e
  by_cases h : i ∈ run n a s ∧ j ∈ run n a s
  · rw [w.eval_in _ e h.1 h.2,w.eval_in q e h.1 h.2,r]
  · rw [w.eval_out _ e h,w.eval_out q e h,l]

end Weld

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
