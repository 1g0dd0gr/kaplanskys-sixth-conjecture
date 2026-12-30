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

public import LeanK6.ColoredSpheres.RibbonOperators.Tracks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Ordinary colored loops, invariant representations and surjectivity of Artin lifts -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

def loopsOf (p : List I) : Subgroup (U p ≃ₗ[k] U p) where
  carrier := {f | Walk C T f}
  one_mem' := .refl _
  mul_mem' := fun {f g} hf hg => Walk.cat hg hf
  inv_mem' := fun {f} hf => Walk.inv hf

abbrev loops (p : List (Fin n)) := loopsOf (letter e) T p

theorem loop_walk {p : List I} (g : loopsOf C T p) : Walk C T g.val := g.property

def fixedOf (p : List I) :
    loopsOf C T p →* Module.End k (invSpace (A p)) where
  toFun g := onInv (A p) (A p) g.val.toLinearMap (loop_walk C T g).equiv
  map_one' := rfl
  map_mul' _ _ := rfl

abbrev fixedAction (p : List (Fin n)) := fixedOf (letter e) T p

theorem fixed_val {p : List I} (g : loopsOf C T p) (x : invSpace (A p)) :
    (fixedOf C T p g x).val = g.val x.val := rfl

def liftLoop {p : List I} (g : colored p) : loopsOf C T p :=
  let h := track_exists C T g.val (p:=p) (q:=p) rfl g.property
  ⟨h.choose,h.choose_spec.2.1⟩

theorem liftLoop_track {p : List I} (g : colored p) :
    Tracks C T g.val (liftLoop C T g).val :=
  (track_exists C T g.val (p:=p) (q:=p) rfl g.property).choose_spec.1

def artinLoopsOf (p : List I) : colored p →* loopsOf C T p where
  toFun := liftLoop C T
  map_one' := Subtype.ext ((liftLoop_track C T (1 : colored p)).unique (track_refl C T p.length p))
  map_mul' g h := Subtype.ext ((liftLoop_track C T (g*h)).unique
    ((liftLoop_track C T h).cat (liftLoop_track C T g)))

abbrev artinLoops (p : List (Fin n)) := artinLoopsOf (letter e) T p

theorem artinLoops_surj (p : List I) : Function.Surjective (artinLoopsOf C T p) := by
  intro f
  obtain ⟨g,hg⟩ := (loop_walk C T f).tracks rfl
  let g' : colored p := ⟨g,hg.labels⟩
  exact ⟨g',Subtype.ext ((liftLoop_track C T g').unique hg)⟩

def artinOf (p : List I) : colored p →* Module.End k (invSpace (A p)) :=
  (fixedOf C T p).comp (artinLoopsOf C T p)

abbrev artinAction (p : List (Fin n)) := artinOf (letter e) T p

theorem artin_val {p : List I} (g : colored p) (x : invSpace (A p)) :
    (artinOf C T p g x).val = (liftLoop C T g).val x.val := rfl

theorem Tracks.artin {C : I → Label k J} {T : Crossing k J} {p : List I} {g : colored p}
    {f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X} (hf : Tracks C T g.val f)
    (x : invSpace (wordOf C p).act) : (artinOf C T p g x).val = f x.val := by
  rw [artin_val,(liftLoop_track C T g).unique hf]

theorem Tracks.power {C : I → Label k J} {T : Crossing k J} {p : List I} {m : ℕ}
    {g : DiskBraids.Disk m} {f : (wordOf C p).X ≃ₗ[k] (wordOf C p).X}
    (hf : Tracks C T g f) (n : ℕ) : Tracks C T (g^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact track_refl C T _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact hf.cat ih

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

