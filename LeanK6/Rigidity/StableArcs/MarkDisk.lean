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

public import LeanK6.Rigidity.StableArcs.MarkGerm
public import LeanK6.Rigidity.StableArcs.ArcBase
public import LeanK6.Rigidity.Monodromy.Node

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Polynomial
open NodeFamily
variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)

namespace Rotation

def labels (h : 3 ≤ p.length) : Option (Fin (p.length - 1)) ≃ Fin p.length :=
  Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]; omega)

def marked (h : 3 ≤ p.length) : Marked (p.length - 1) where
  enough := by omega
  point := (Geo.origin p.length).val ∘ labels p h
  distinct := (Geo.origin p.length).property.comp (labels p h).injective

variable (h : 3 ≤ p.length)

def vector : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

def realized : (marked p h).Model (fun _ => vector) := (marked p h).present _

variable (i : Fin p.length) (l : ℕ)

def slots (j : RawSlot p.length) : ℂ[X] :=
  let e := (labels p h).symm
  let Y := realized p h
  j.elim (fun k => C (Y.place (e k))) (fun k => Y.tangent (e i) l (e k))

def readings (t : ℂ) (j : RawSlot p.length) := (slots p h i l j).eval t

theorem meromorphic (j : RawSlot p.length) : MeromorphicAt (fun t => readings p h i l t j) 0 :=
  (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (slots p h i l j) 0 (Set.mem_univ _)).meromorphicAt

theorem readings_eq (t : Arc.Rim) :
    rawPoint p (markingOrdered p i l t) = readings p h i l t.val := by
  rw [markingRaw_eq]
  funext j
  rcases j with k|k
  · simp only [readings,slots,Sum.elim_inl,eval_C,Marked.Model.place_eq]
    simp [marked,markingRaw]
  · let u : ℂˣ := Units.mk0 t.val t.property.1
    have e := (realized p h).tangent_eval ((labels p h).symm i) l u ((labels p h).symm k)
    change (if k = i then Complex.I * (u : ℂ) ^ l else Complex.I) = _
    simp only [readings,slots,Sum.elim_inr,show t.val = (u : ℂ) from rfl,e,
      (labels p h).symm.injective.eq_iff]
    by_cases g : k = i
    · rw [ite_eq_left g,ite_eq_left g]
      rfl
    · rw [ite_eq_right g,ite_eq_right g,mul_one]
      rfl

end Rotation

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
