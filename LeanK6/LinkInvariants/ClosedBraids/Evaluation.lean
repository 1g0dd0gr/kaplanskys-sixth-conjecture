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
public import LeanK6.LinkInvariants.ClosedBraids.Existence
public import LeanK6.LinkInvariants.Braiding.Evaluation
public import LeanK6.Rigidity.SphereComparisons.PostLattice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.Braiding LeanK6.Divisibility.LinkApprox
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.Statements LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon LeanK6.Statements.Links
open LeanK6.PeriodMaps.Atlas
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6500
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
  {n : ℕ} {d : Fin n → ℕ} (ρ : J ≃ₐ[K] SplitAlg K d)
  (T : LeanK6.ColoredSpheres.Braid.Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
  {p : List (Fin n)} {S : Stereo} {u : Script p p} {L : FramedLink (Fin n)}

theorem operator_from_sections (S : Stereo) (u : Script p p) {g : Perm p.length} {b : Travel g}
    (h : g ∈ young p.get) (hb : Sections S (shadow (locus S u)) b) :
    Links.value (Code.simple ρ) T hs u.draw =
      Closure.matrix ρ p p (artinLoops ρ T p (artin p (PathClasses.loop (painted p b h)))).val := by
  rw [geometric_recovers S u h hb]
  exact u.operator ρ T hs

theorem geometric_operator (u : Script p p) :
    Links.value (Code.simple ρ) T hs u.draw =
      Closure.matrix ρ p p (artinLoops ρ T p (artin p (loopClass u))).val := by
  rw [geometric_artin]
  exact u.operator ρ T hs

theorem drawn_closure_spatial (L : FramedLink (Fin n)) :
    ∃ (S : Stereo) (p : List (Fin n)) (u : Script p p),
      NoBends u.draw ∧ L = Closure.close u.draw ∧ Realizes S u L ∧
      Links.value (Code.simple ρ) T hs u.draw =
        Closure.matrix ρ p p (artinLoops ρ T p (artin p (loopClass u))).val := by
  obtain ⟨S, p, u, hn, he, hr⟩ := braid_closure_spatial L
  exact ⟨S, p, u, hn, he, hr, geometric_operator ρ T hs u⟩

def linearLoops (p : List (Fin n)) :
    DiskBraids.colored p →* Module.End K (Closure.X ρ p) where
  toFun a := (artinLoops ρ T p a).val.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul]; rfl

variable [CharZero K] [∀ i, NeZero (d i)]

theorem Realizes.trace (h : Realizes S u L) :
    L.value (Code.simple ρ) T hs ρ =
      LinearMap.trace K _ (artinLoops ρ T p (artin p (loopClass u))).val.toLinearMap := by
  rw [h.closure, Closure.close_trace, geometric_operator]
  exact (LinearMap.trace_eq_matrix_trace K (Closure.basis ρ p) _).symm

theorem Realizes.trace_from_sections (h : Realizes S u L) {g : Perm p.length} {b : Travel g}
    (hg : g ∈ young p.get) (hb : Sections S (shadow (locus S u)) b) :
    L.value (Code.simple ρ) T hs ρ =
      LinearMap.trace K _ (artinLoops ρ T p (artin p (PathClasses.loop (painted p b hg)))).val.toLinearMap := by
  rw [geometric_loop S u hg hb]
  exact h.trace ρ T hs

theorem simple_trace_spatial (L : FramedLink (Fin n)) :
    ∃ (S : Stereo) (q : List (Fin n)) (u : Script q q) (l : ℕ),
      L = Closure.close u.draw ∧ Realizes S u L ∧ 0 < l ∧
      artin q (loopClass u) ^ l ∈ DiskBraids.pure (DiskBraids.colored q) ∧
      L.value (Code.simple ρ) T hs ρ =
        ∑ i, (d i : K) * LinearMap.trace K _ (postcompositionAction ρ T i q (artin q (loopClass u))) := by
  obtain ⟨S, q, u, _, he, hr⟩ := braid_closure_spatial L
  obtain ⟨l, hl, hp⟩ := exists_positive_pure_power q (artin q (loopClass u))
  exact ⟨S, q, u, l, he, hr, hl, hp,
    (hr.trace ρ T hs).trans (loop_trace ρ T q (artin q (loopClass u)))⟩

open LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

theorem Realizes.framed_trace (h : Realizes S u L) (θ : Fin n → Kˣ) :
    L.value (Code.simple ρ) T hs ρ =
      LinearMap.trace K _ (framedAction p θ (linearLoops ρ T p) (framedLoop u)) := by
  rw [framedOperator]
  have e := h.trace ρ T hs
  rw [geometric_artin] at e
  exact e

theorem loop_trace_spatial (p : List (Fin n)) (β : LoopGroup p) :
    ∃ (S : Stereo) (u : Script p p), Realizes S u (Closure.close u.draw) ∧
      loopClass u = β ∧ (Closure.close u.draw).value (Code.simple ρ) T hs ρ =
      LinearMap.trace K _ (artinLoops ρ T p (artin p β)).val.toLinearMap := by
  obtain ⟨S, u, h, rfl⟩ := realize_loop p β
  exact ⟨S, u, h, rfl, h.trace ρ T hs⟩

end LeanK6.Divisibility.SpatialBraid
end

