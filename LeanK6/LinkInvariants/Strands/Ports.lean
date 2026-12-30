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

public import LeanK6.LinkInvariants.Strands.Read

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

inductive Port (D : Type) where
  | blank
  | source (d : D)
  | sink (d : D)
  | free

abbrev Site (D : Type) := E3 → Port D

namespace Port
variable {a b c : Port D} {F G H K : D → Prop} {d e : D}

def holds (a : Port D) (F G : D → Prop) : Prop := match a with
  | blank => (∀ d, ¬ F d) ∧ ∀ d, ¬ G d
  | source d => (∀ e, F e ↔ d = e) ∧ ∀ e, ¬ G e
  | sink d => (∀ e, ¬ F e) ∧ ∀ e, G e ↔ d = e
  | free => ∀ d, F d ↔ G d

inductive Fills : Port D → Port D → Prop
  | same (a : Port D) : Fills a a
  | enlarge : Fills blank free

inductive Fits : Port D → Port D → Port D → Prop
  | left {a c : Port D} : Fills a c → Fits a blank c
  | right {a c : Port D} : Fills a c → Fits blank a c
  | direct (d : D) : Fits (source d) (sink d) free
  | reverse (d : D) : Fits (sink d) (source d) free

theorem Fills.holds_mono (p : Fills a b) (h : holds a F G) : holds b F G := by
  cases p with
  | same => exact h
  | enlarge => exact fun d => iff_of_false (h.1 d) (h.2 d)

theorem Fits.symm (p : Fits a b c) : Fits b a c := by
  cases p with
  | left x => exact .right x
  | right x => exact .left x
  | direct d => exact .reverse d
  | reverse d => exact .direct d

theorem Fits.combine (p : Fits a b c) (q : holds a F G) (r : holds b H K) :
    holds c (fun d => F d ∨ H d) (fun d => G d ∨ K d) := by
  cases p with
  | left v =>
    have e : (fun d => F d ∨ H d) = F := funext fun d => propext (or_iff_left (r.1 d))
    have f : (fun d => G d ∨ K d) = G := funext fun d => propext (or_iff_left (r.2 d))
    rw [e,f]
    exact v.holds_mono q
  | right v =>
    have e : (fun d => F d ∨ H d) = H := funext fun d => propext (or_iff_right (q.1 d))
    have f : (fun d => G d ∨ K d) = K := funext fun d => propext (or_iff_right (q.2 d))
    rw [e,f]
    exact v.holds_mono r
  | direct d =>
    exact fun i => (or_iff_left (r.1 i)).trans ((q.1 i).trans
      (((or_iff_right (q.2 i)).trans (r.2 i)).symm))
  | reverse d =>
    exact fun i => (or_iff_right (q.1 i)).trans ((r.1 i).trans
      (((or_iff_left (r.2 i)).trans (q.2 i)).symm))

theorem Fits.disjoint (p : Fits a b c) (q : holds a F G) (r : holds b H K) (d e : D) :
    (F d → H e → False) ∧ (G d → K e → False) := by
  cases p with
  | left => exact ⟨fun _ => r.1 _,fun _ => r.2 _⟩
  | right => exact ⟨fun u _ => q.1 _ u,fun u _ => q.2 _ u⟩
  | direct => exact ⟨fun _ => r.1 _,fun u _ => q.2 _ u⟩
  | reverse => exact ⟨fun u _ => q.1 _ u,fun _ => r.2 _⟩

end Port

def Fills (U Y : Site D) : Prop := ∀ p, Port.Fills (U p) (Y p)
def Fits (U Y Z : Site D) : Prop := ∀ p, Port.Fits (U p) (Y p) (Z p)

def reaches (x y : V → E3) (d : V → D) (p : E3) (c : D) : Prop :=
  ∃ i, d i = c ∧ ∃ s ∈ Ico (0:ℝ) 1, blend (x i) (y i) s = p

structure Proper (U : Site D) (x y : V → E3) (d : V → D) : Prop where
  front : Clear x y
  back : Clear y x
  site : ∀ p, (U p).holds (reaches x y d p) (reaches y x d p)

end LeanK6.Divisibility.Strands
end

