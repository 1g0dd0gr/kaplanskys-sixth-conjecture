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

public import LeanK6.Moduli.Stacks.GeneralForms.Along

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms


open Cochain Point BoundaryRigidity.Tangent LeanK6.Statements.Slices

variable {A N D : Cover} {s : Model A} {u : Model N} {r : Model D}
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

abbrev sliceValue (g : Cover.Map A N) (hg : theory.Alg s u g) (w : N.space → N.space → E)
    (x : A.space) (v : s.K.E) : E :=
  differential u w (g.map x) (direction (s:=s) (t:=u) (f:=g.map) hg x v)

def standard (s : Model A) : Test (Point A) := ⟨A,s,𝟭 _⟩

theorem standard_admissible (s : Model A) :
    (Point.canonical theory s).Admissible (Point.canonical theory s) (standard s).map := by
  refine ⟨fun _ ss => ss,?_⟩
  intro L ss c
  obtain ⟨z,rfl⟩ := L.class_surjective c
  rfl

def standard_lift (g : Cover.Map A N) (hf : theory.Alg s u g) :
    (standard s).Lift (standard u) (Point.map g) := ⟨g,hf,rfl⟩

variable (ρ : N.group →* Module.End ℂ E) (ss : Semisimple ρ) (c : H1 ρ)

include ss in
theorem recover (g : Cover.Map A N) (hg : theory.Alg s u g) (x : A.space) (v : s.K.E) :
    (standard s).atModel ((frame N ρ).pull (Point.map g))
      ((frame N ρ).pullH (Point.map g) (frameH ρ c)) ⟨x⟩ v =
      sliceValue g hg (u.form ρ c) x v := by
  unfold sliceValue
  rw [← BoundaryRigidity.Tangent.pull (s:=s) (t:=u) (f:=g) hg ρ ss c]
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

variable (f : Cover.Map (A.prod D) N)

include ss in
theorem transport_forms (hf : ∀ d, theory.Alg s u (slice f d))
    (d d' : D.space) (γ : D.group) (x : A.space) (v : s.K.E) :
    sliceValue (slice f d') (hf d') (u.form ρ c) x v =
      transport f ρ γ (sliceValue (slice f d) (hf d) (u.form ρ c) x v) := by
  rw [← recover ρ ss c _ (hf d'),← recover ρ ss c _ (hf d)]
  exact (standard s).along_hol ⟨x⟩ (frame N ρ) (frameH ρ c)
    (alongPath (Point.family f) (edge (⟨d⟩ : Point D) ⟨d'⟩ γ)) (Q:=standard u)
    (standard_admissible u) (standard_lift _ (hf d)) (standard_lift _ (hf d')) v
    (frame_semisimple ρ ss)

include ss in
theorem cover_lemma_4_1 (hf : theory.Alg (s.prod r) u f)
    (d d' : D.space) (γ : D.group) (x : A.space) (v : s.K.E) :
    sliceValue (slice f d') (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf d')
      (u.form ρ c) x v =
    transport f ρ γ (sliceValue (slice f d) (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf d)
      (u.form ρ c) x v) :=
  transport_forms ρ ss c f (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf) d d' γ x v


end LeanK6.Divisibility.GeneralForms
end
