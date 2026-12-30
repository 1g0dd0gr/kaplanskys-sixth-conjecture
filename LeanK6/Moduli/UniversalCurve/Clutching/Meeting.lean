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

public import LeanK6.Moduli.UniversalCurve.Clutching.Projections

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

def Perpendicular (J : Join t s n a) (p : Data.Moving x) (q : Data.Moving y) : Prop :=
  ∀ ⦃j⦄, peg J ≠ j → ∀ ⦃u v⦄, u ≠ v → p.num (peg J) j * q.den u v = 0

def minor {d : Data m R} (p q : Data.Moving d) (i j : Fin m) : R :=
  p.num i j * q.den i j - q.num i j * p.den i j

theorem minor_scale {d : Data m R} {p q : Data.Moving d} (g : p.Same q) (b : Data.Moving d)
    {i j : Fin m} (e : i ≠ j) :
    ∃ u : Rˣ, minor q b i j = u.val * minor p b i j := by
  obtain ⟨u,h,l⟩ := g.scale e
  exact ⟨u,by rw [minor,minor,h,l]; ring⟩

theorem minor_zero {d : Data m R} (p q : Data.Moving d) :
    (∀ ⦃i j⦄, i ≠ j → minor p q i j = 0) ↔ p.Same q :=
  ⟨fun h _ _ e => sub_eq_zero.mp (h e),fun h _ _ e => sub_eq_zero.mpr (h e)⟩

theorem cancel_coprime {u v c : R} (l : IsCoprime u v) (e : u * c = 0) (g : v * c = 0) :
    c = 0 := by
  obtain ⟨r,s,h⟩ := l
  rw [← one_mul c,← h,add_mul,mul_assoc,mul_assoc,e,g,mul_zero,mul_zero,add_zero]

theorem minor_kill {d : Data m R} {p : Data.Moving d} {l : Fin m} {c : R}
    (h : ∀ ⦃a⦄, l ≠ a → p.num l a * c = 0) {i j : Fin m} (e : i ≠ j) :
    minor p (marked d (some l)) i j * c = 0 := by
  change (p.num i j * d.den i l j - d.num i l j * p.den i j) * c = 0
  by_cases f : i = l
  · subst i
    rw [d.zero,zero_mul,sub_zero,mul_right_comm,h e,zero_mul]
  have s : (p.den i l - p.num i l) * c = 0 := by
    apply cancel_coprime (p.coprime (Ne.symm f))
    · rw [mul_left_comm,h (Ne.symm f),mul_zero]
    · rw [← mul_assoc,mul_comm _ (_ - _),p.swap f,mul_right_comm,h (Ne.symm f),zero_mul]
  have u : p.den i l *
      ((p.num i j * d.den i l j - d.num i l j * p.den i j) * c) = 0 := by
    linear_combination c * p.incidence e f - (d.num i l j * p.den i j) * s
  exact cancel_coprime (p.coprime f).symm u (by
    linear_combination u - (p.num i j * d.den i l j - d.num i l j * p.den i j) * s)

variable {p p' : Data.Moving x} {q q' : Data.Moving y}

theorem perpendicular_iff :
    Perpendicular J p q ↔
      ∀ ⦃i j⦄, i ≠ j → ∀ ⦃u v⦄, u ≠ v →
        minor p (marked x (some (peg J))) i j * minor q (marked y none) u v = 0 := by
  constructor
  · intro h i j e u v g
    change minor p _ i j * (q.num u v * 0 - 1 * q.den u v) = 0
    rw [mul_zero,one_mul,zero_sub,mul_neg]
    rw [minor_kill (c:=q.den u v) (fun _ r => h r g) e,neg_zero]
  · intro h j e u v g
    have z := h e g
    change (p.num (peg J) j * x.den (peg J) (peg J) j -
      x.num (peg J) (peg J) j * p.den (peg J) j) * (q.num u v * 0 - 1 * q.den u v) = 0 at z
    rw [x.zero,zero_mul,sub_zero,mul_zero,one_mul,zero_sub,mul_neg,neg_eq_zero,
      mul_right_comm] at z
    exact (Data.Reads.zero x (peg J) j).unit.mul_left_inj.mp (z.trans (zero_mul _).symm)

theorem Perpendicular.congr (e : Perpendicular J p q) (h : p.Same p') (g : q.Same q') :
    Perpendicular J p' q' := by
  intro j d u v l
  obtain ⟨r,a,_⟩ := h.scale d
  obtain ⟨s,_,b⟩ := g.scale l
  rw [a,b,mul_mul_mul_comm,e d l,mul_zero]

theorem parent_right (J : Join t s n a) (p : Data.Moving x) (y : Data s R) :
    Perpendicular J p (marked y none) := by
  intro j d u v l
  exact mul_zero _

theorem parent_left (J : Join t s n a) (x : Data t R) (q : Data.Moving y) :
    Perpendicular J (marked x (some (peg J))) q := by
  intro j d u v l
  change x.num (peg J) (peg J) j * q.den u v = 0
  rw [x.zero,zero_mul]

theorem field_branches [IsDomain R] (h : Perpendicular J p q) :
    p.Same (marked x (some (peg J))) ∨ q.Same (marked y none) := by
  rw [← minor_zero,← minor_zero]
  by_cases l : ∀ ⦃i j⦄, i ≠ j → minor p (marked x (some (peg J))) i j = 0
  · exact .inl l
  right
  intro u v e
  by_contra hn
  exact l (fun _ _ g => (mul_eq_zero.mp (perpendicular_iff.mp h g e)).resolve_right hn)

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
