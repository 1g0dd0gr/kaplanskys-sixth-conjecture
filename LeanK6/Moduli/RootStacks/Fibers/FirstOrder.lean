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

public import LeanK6.Moduli.RootStacks.Fibers.AtOutput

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

abbrev overDual (d : Data m R) := d.push (inlHom R R)

abbrev Infinitesimal (d : Data m R) := Moving (overDual d)

def reduction (p : Infinitesimal d) : Moving d := p.push (fstHom R R R).toRingHom

def At (d : Data m R) (l : Option (Fin m)) (A : Distance m) : Prop :=
  l.elim (Output d A) fun i => Input d i A

def Germ (p : Infinitesimal d) (l : Option (Fin m)) : Prop :=
  (reduction p).Same (marked d l)

def Coordinate (p : Infinitesimal d) (l : Option (Fin m)) (A : Distance m) (u : R) : Prop :=
  l.elim (p.ReciprocalAt A.a A.b (inr u)) fun i =>
    p.AffineAt A.a A.b (inl (d.read A.a i A.b) + inr u)

theorem unit_near (t : DualNumber R) (w : R) : IsUnit (1 - t * inr w) := by
  rw [isUnit_iff_isUnit_fst]
  simp

theorem dual_read (h : d.Reads i k j u) :
    (overDual d).Reads i k j (inl u) := h.push (inlHom R R)

theorem dual_read_eq (h : d.Reads i k j u) :
    (overDual d).read i k j = inl u := (dual_read h).read_eq

theorem dual_reaches (h : d.reaches A i) : (overDual d).reaches A i :=
  reads (dual_read h).unit

theorem dual_contains (h : d.contains A B) : (overDual d).contains A B :=
  ⟨dual_reaches h.1,dual_reaches h.2⟩

theorem dual_slope (h : d.contains A B) :
    (overDual d).slope A B = inl (d.slope A B) := by
  unfold slope
  rw [dual_read_eq h.1,dual_read_eq h.2,inl_sub]

theorem Input.dual (h : Input d i A) : Input (overDual d) i A :=
  ⟨dual_reaches h.finite,fun _ e => dual_contains (h.minimal e)⟩

theorem Output.dual (h : Output d A) : Output (overDual d) A :=
  fun i => dual_reaches (h i)

theorem At.covers (h : At d l A) (g : At d l B) : d.contains A B := by
  cases l with
  | none => exact Output.contains g A
  | some i =>
    change Input d i A at h
    change Input d i B at g
    obtain ⟨j,e,v⟩ := g.exists_index
    have a := h.minimal e
    exact ⟨reads (Reads.compose B.ne e v.1 v.2 a.1).unit,
      reads (Reads.compose B.ne e v.1 v.2 a.2).unit⟩

variable {p q : Infinitesimal d}

theorem Coordinate.respects (z : p.Same q) (e : p.Coordinate l A u) :
    q.Coordinate l A u := by
  cases l with
  | none =>
    change p.ReciprocalAt _ _ (inr u) at e
    change q.ReciprocalAt _ _ (inr u)
    apply (e.unit A.ne).mul_right_inj.mp
    rw [z A.ne,e]
    ring
  | some i =>
    change p.AffineAt _ _ (inl _ + inr u) at e
    change q.AffineAt _ _ (inl _ + inr u)
    apply (e.unit A.ne).mul_left_inj.mp
    rw [← z A.ne,e]
    ring

theorem Coordinate.unique (h : p.Coordinate l A u) (e : p.Coordinate l A v) :
    u = v := by
  cases l with
  | none =>
    exact congrArg TrivSqZeroExt.snd (ReciprocalAt.unique A.ne h e)
  | some i =>
    have c : (inl (d.read A.a i A.b) + inr u : DualNumber R) =
        inl (d.read A.a i A.b) + inr v :=
      AffineAt.unique A.ne h e
    exact congrArg TrivSqZeroExt.snd (add_left_cancel c)

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
