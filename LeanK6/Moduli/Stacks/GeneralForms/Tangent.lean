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

public import LeanK6.Moduli.Stacks.GeneralForms.ChartIso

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

variable {A B D : Orbifold.Atlas}

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]


variable {I J : Type*} (P : I → Test A.Orb) (Q : J → Test B.Orb)

def StackHol (F : A.Map B) : Prop :=
  ∀ i, ∃ j, Nonempty ((P i).StackLift (Q j) F.induced)

theorem HolomorphicOn.stack {P : I → Test A.Orb} {Q : J → Test B.Orb}
    {F : A.Map B} (h : HolomorphicOn P Q F) : StackHol P Q F := by
  intro i
  obtain ⟨j,⟨u⟩⟩ := h i
  exact ⟨j,⟨u.toStack⟩⟩

theorem stack_pull (E : LocalSystem B.Orb) (b : E.Z) (h : Tested Q E b)
    (F : A.Map B) (hf : StackHol P Q F) : Tested P (E.pull F.induced) (E.pullZ F.induced b) := by
  refine ⟨Normalized.pull F E b h.1,fun i => ?_⟩
  obtain ⟨j,⟨u⟩⟩ := hf i
  exact (P i).stack_harmonic (Q j) _ u E b h.1 (h.2 j)

def tangents (ξ : C(V,A.Obj)) (x : V) : Set V :=
  {v | ∃ γ : ℝ → V, γ 0 = x ∧ HasDerivAt γ v 0 ∧
    ∀ᶠ t in 𝓝 0, Generated P ((chart (A:=A) ξ).edge x (γ t))}

def SpansAt (ξ : C(V,A.Obj)) (x : V) : Prop :=
  Submodule.span ℝ (tangents P ξ x) = ⊤

theorem tangents_of_local (ξ : C(V,A.Obj)) (x : V)
    (h : ∀ᶠ y in 𝓝 x, Generated P ((chart (A:=A) ξ).edge x y)) :
    SpansAt P ξ x := by
  refine top_unique (fun v _ => Submodule.subset_span ?_)
  have d : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have e : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using d.continuousAt.tendsto
  exact ⟨_,by simp,d,e.eventually h⟩

theorem Spans.atPoint {P : I → Test A.Orb} (h : Spans P) (ξ : C(V,A.Obj)) (x : V) :
    SpansAt P ξ x :=
  tangents_of_local P ξ x (Eventually.of_forall fun _ => h _)

variable {P} {E L : LocalSystem A.Orb} {b : E.Z} {c : L.Z}
    (hb : Tested P E b) (hc : Tested P L c) (T : E.Flat L)
    (e : T.pushH (E.classOf b) = L.classOf c)

include hb hc e

theorem Generated.period {x y : A.Orb} {q : x ⟶ y} (h : Generated P q) :
    c.val x y q = (T.pushZ b).val x y q := by
  change c.val x y q = T.app x (b.val x y q)
  induction h with
  | image i p => exact (P i).class_unique E b (hb.2 i) c (hc.2 i) T e p
  | jump g => rw [hb.1,hc.1,map_zero]
  | comp h k i j => rw [b.property,c.property,map_add,T.natural,i,j]

theorem direction_value (ξ : C(V,A.Obj)) {x v : V} (h : v ∈ tangents P ξ x)
    (hf : (chart (A:=A) ξ).RegularAt E b x) (hg : (chart (A:=A) ξ).RegularAt L c x) :
    (chart (A:=A) ξ).form L c x v = (chart (A:=A) ξ).form L (T.pushZ b) x v := by
  obtain ⟨γ,hx,hd,hq⟩ := h
  have hf' := ((chart (A:=A) ξ).post E b T x hf).1
  apply ((chart (A:=A) ξ).curve L c x hg hx hd).unique
  intro ℓ
  apply ((chart (A:=A) ξ).curve L (T.pushZ b) x hf' hx hd ℓ).congr_of_eventuallyEq
  filter_upwards [hq] with t ht
  exact congrArg ℓ (ht.period hb hc T e)

theorem tangent_equivariance (ξ : C(V,A.Obj)) {x : V} (h : SpansAt P ξ x)
    (hf : (chart (A:=A) ξ).RegularAt E b x) (hg : (chart (A:=A) ξ).RegularAt L c x) (v : V) :
    (chart (A:=A) ξ).form L c x v =
      T.app (A.vertex (ξ x)) ((chart (A:=A) ξ).form E b x v) := by
  refine Eq.trans ?_ (((chart (A:=A) ξ).post E b T x hf).2 v)
  have hv : v ∈ Submodule.span ℝ (tangents P ξ x) := by rw [show _ = ⊤ from h]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv => exact direction_value hb hc T e ξ hv hf hg
  | zero => rw [map_zero,map_zero]
  | add u v _ _ hu hv => rw [map_add,map_add,hu,hv]
  | smul a u _ hu => rw [map_smul,map_smul,hu]


end LeanK6.Divisibility.GeneralForms
end
