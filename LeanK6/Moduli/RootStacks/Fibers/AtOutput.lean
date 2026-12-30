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

public import LeanK6.Moduli.RootStacks.Fibers.AtInput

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

variable {d : Data m R} {A B : Distance m} {p : Moving d}

def Output (d : Data m R) (A : Distance m) : Prop := ∀ i, d.reaches A i

theorem difference (e : a ≠ b) (g : i ≠ j)
    (x : d.Reads a i b u) (y : d.Reads a j b v) (z : d.Reads a k b w) :
    (w-u) * d.den i k j = d.num i k j * (v-u) := by
  have r := (marked d (some k)).change e g x y
  change d.num a k b * d.den i k j =
    (u * d.den i k j + (v-u) * d.num i k j) * d.den a k b at r
  apply z.unit.mul_left_inj.mp
  rw [z] at r
  linear_combination r

namespace Output

theorem contains (h : Output d A) (B : Distance m) : d.contains B A :=
  ⟨h B.a,h B.b⟩

theorem differences (h : Output d A) (g : i ≠ j) (k : Fin m) :
    (d.read A.a k A.b - d.read A.a i A.b) * d.den i k j =
      d.num i k j * (d.read A.a j A.b - d.read A.a i A.b) :=
  difference A.ne g (h i) (h j) (h k)

def translate (h : Output d A) (w : R)
    (e : ∀ i, IsUnit (1 - d.read A.a i A.b * w)) : Moving d where
  num i _ := 1 - d.read A.a i A.b * w
  den i j := (d.read A.a j A.b - d.read A.a i A.b) * w
  coprime {i j} _ := ⟨(↑(e i).unit⁻¹ : R),0,by rw [zero_mul,add_zero]; exact (e i).val_inv_mul⟩
  swap _ := by ring
  incidence {i j a} g _ := by
    linear_combination (1 - d.read A.a i A.b * w)*w*h.differences g a

theorem translate_at (h : Output d A) (w : R)
    (e : ∀ i, IsUnit (1 - d.read A.a i A.b * w)) :
    (h.translate w e).ReciprocalAt A.a A.b w := by
  simp only [ReciprocalAt,translate,(Reads.one d A.ne).read_eq,(Reads.zero d A.a A.b).read_eq]
  ring

theorem unique (h : Output d A) (s : p.ReciprocalAt A.a A.b w)
    (e : ∀ i, IsUnit (1 - d.read A.a i A.b * w)) :
    p.Same (h.translate w e) := by
  intro i j l
  exact (mul_comm _ _).trans (p.projective A.ne l (h i) (h j) s).symm

end Output

theorem reciprocal_change (h : d.contains B A) (s : p.ReciprocalAt A.a A.b w)
    (e : w^2 = 0) : p.ReciprocalAt B.a B.b (d.slope B A * w) := by
  have g := p.projective A.ne B.ne h.1 h.2 s
  unfold ReciprocalAt slope
  let x := d.read A.a B.a A.b
  let y := d.read A.a B.b A.b
  linear_combination (1+x*w)*g +
    (x*x*p.den B.a B.b + x*(y-x)*p.num B.a B.b)*e

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
