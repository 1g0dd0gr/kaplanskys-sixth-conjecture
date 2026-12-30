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

public import LeanK6.Moduli.RootStacks.Fibers.Translation
public import LeanK6.Moduli.RootStacks.Ratios.JetAxes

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

theorem coordinate_chain (g : k ≠ i) (h : k ≠ j)
    (a : p.AffineAt k i u) (b : p.AffineAt k j v) :
    u * d.den k j i = d.num k j i * v := by
  apply (a.unit g).mul_left_inj.mp
  apply (b.unit h).mul_left_inj.mp
  have l := p.incidence g h
  rw [a,b] at l
  linear_combination l

theorem transport (e : d.contains A B) (h : p.AffineAt A.a A.b w) :
    p.AffineAt B.a B.b (d.origin A B + d.slope A B * w) :=
  p.affine B.ne A.ne e.1 e.2 h

structure Input (d : Data m R) (k : Fin m) (A : Distance m) : Prop where
  finite : d.reaches A k
  minimal : ∀ ⦃j⦄ (h : k ≠ j), d.contains A ⟨k,j,h⟩

def rate (d : Data m R) (k : Fin m) (A : Distance m) (j : Fin m) : R :=
  d.read k A.b j - d.read k A.a j

theorem rate_law (h : Input d k A) (g : k ≠ i) (l : k ≠ j) :
    rate d k A i * d.den k j i = d.num k j i * rate d k A j := by
  have a := coordinate_chain (p:=marked d (some A.a)) g l (h.minimal g).1 (h.minimal l).1
  have b := coordinate_chain (p:=marked d (some A.b)) g l (h.minimal g).2 (h.minimal l).2
  dsimp only [rate] at *
  rw [sub_mul,mul_sub,a,b]

def Input.translate (h : Input d k A) (w : R)
    (e : ∀ ⦃j⦄, k ≠ j → IsUnit (1 - rate d k A j * w)) : Translation d k where
  delta j := rate d k A j * w
  open_set := e
  compatibility _ _ g l := by
    rw [mul_right_comm,rate_law h g l,mul_assoc]

theorem transport_increment {l : Fin m} (h : d.contains A B) (g : d.reaches A l)
    (e : p.AffineAt A.a A.b (d.read A.a l A.b + w)) :
    p.AffineAt B.a B.b (d.read B.a l B.b + d.slope A B * w) := by
  have a := transport (p:=marked d (some l)) h g
  have s : d.read B.a l B.b = d.origin A B + d.slope A B * d.read A.a l A.b :=
    Reads.read_eq a
  rw [s,add_assoc,← mul_add]
  exact transport h e

theorem Input.coordinate (h : Input d k A) (p : Moving d)
    (e : p.AffineAt A.a A.b (d.read A.a k A.b + w)) (g : k ≠ j) :
    p.AffineAt k j (rate d k A j * w) := by
  have l := transport_increment (h.minimal g) h.finite e
  change p.AffineAt k j (d.read k k j + rate d k A j * w) at l
  rwa [(Reads.zero d k j).read_eq,zero_add] at l

theorem Input.exists_index (h : Input d k A) :
    ∃ j, ∃ l : k ≠ j, d.contains ⟨k,j,l⟩ A := by
  by_cases g : k = A.a
  · exact ⟨A.b,by rw [g]; exact A.ne,h.finite,reads (Reads.one d A.ne).unit⟩
  exact ⟨A.a,g,h.finite,reads (Reads.zero d _ _).unit⟩

theorem Input.translate_at (h : Input d k A) (w : R)
    (e : ∀ ⦃j⦄, k ≠ j → IsUnit (1 - rate d k A j * w)) :
    (h.translate w e).point.AffineAt A.a A.b (d.read A.a k A.b + w) := by
  obtain ⟨j,l,g⟩ := h.exists_index
  have r := (h.translate w e).at_origin j
  let B : Distance m := ⟨k,j,l⟩
  change (h.translate w e).point.AffineAt B.a B.b (d.slope A B * w) at r
  have s : d.origin B A = d.read A.a k A.b := rfl
  have a := transport g r
  rw [s,← mul_assoc,slope_inverse g (h.minimal l),one_mul] at a
  exact a

theorem Input.unique (h : Input d k A)
    (s : p.AffineAt A.a A.b (d.read A.a k A.b + w))
    (e : ∀ ⦃j⦄, k ≠ j → IsUnit (1 - rate d k A j * w)) :
    p.Same (h.translate w e).point :=
  (h.translate w e).determined p fun _ g => h.coordinate p s g

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
