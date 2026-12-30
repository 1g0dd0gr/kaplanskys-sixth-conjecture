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

public import LeanK6.Rigidity.BoundaryForms.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (a : E.H)
local notation "Ω" => stack r hm

theorem deck_hol (g : Twisted m r) :
    (Ω).K.Hol (Ω).K (fun x : Labelled m r => g • x) := by
  intro x
  have eq : (Ω).K.c x 0 = g⁻¹ • (Ω).K.c (g • x) 0 := by
    rw [ClosedHermitianForm.centre,ClosedHermitianForm.centre,inv_smul_smul]
  obtain ⟨φ,N,hN,h0,_,eq0,hφ,_,he,_⟩ :=
    (Ω).K.change (g • x) x g⁻¹ _ (ClosedHermitianForm.centre_mem _) _ (ClosedHermitianForm.centre_mem _) eq
  refine ⟨φ,hφ.contDiffAt (hN.mem_nhds h0),eq0,?_⟩
  filter_upwards [hN.mem_nhds h0] with z hz
  exact (congrArg (g • ·) (he z hz)).trans (smul_inv_smul _ _)

def deckDirection (g : Twisted m r) (x : Labelled m r) : (Ω).K.E →L[ℝ] (Ω).K.E :=
  Tangent.direction (s:=Ω) (t:=Ω) (f:=fun y => g • y) (deck_hol hm g) x

theorem deck_eq (g : Twisted m r) (x : Labelled m r) {φ : (Ω).K.E → (Ω).K.E}
    (hc : ContinuousAt φ 0) (h0 : φ 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, g • (Ω).K.c x z = (Ω).K.c (g • x) (φ z)) :
    deckDirection hm g x = fderiv ℝ φ 0 := by
  have : Subsingleton ((Ω).K.chart (g • x)).G := inferInstanceAs (Subsingleton Unit)
  exact Tangent.direction_eq (s:=Ω) (t:=Ω) (f:=fun y => g • y) (deck_hol hm g) x hc h0 he

theorem deck_one (x : Labelled m r) (v : (Ω).K.E) :
    deckDirection hm (1 : Twisted m r) x v = v := by
  have h := deck_eq hm (1 : Twisted m r) x (φ:=id) continuousAt_id rfl
    (Eventually.of_forall (fun z => by rw [one_smul,one_smul]; rfl))
  rw [h,fderiv_id]
  rfl

theorem deck_mul (g k : Twisted m r) (x : Labelled m r) (v : (Ω).K.E) :
    deckDirection hm (g*k) x v =
      deckDirection hm g (k • x) (deckDirection hm k x v) := by
  obtain ⟨φ,hφ,eφ,wφ⟩ := deck_hol hm k x
  obtain ⟨ψ,hψ,eψ,wψ⟩ := deck_hol hm g (k • x)
  have h : Tendsto φ (𝓝 0) (𝓝 0) := by
    simpa only [eφ] using hφ.continuousAt.tendsto
  have w : ∀ᶠ z in 𝓝 0, (g*k) • (Ω).K.c x z = (Ω).K.c ((g*k) • x) ((ψ ∘ φ) z) := by
    filter_upwards [wφ,h.eventually wψ] with z h₁ h₂
    rw [mul_smul,mul_smul,h₁,h₂]
    rfl
  have d := (hφ.differentiableAt (by simp)).restrictScalars ℝ
  have d' : DifferentiableAt ℝ ψ (φ 0) := by
    rw [eφ]
    exact (hψ.differentiableAt (by simp)).restrictScalars ℝ
  rw [deck_eq hm (g*k) x (φ := ψ ∘ φ) (d'.continuousAt.comp d.continuousAt) (by simp [eφ,eψ]) w,
    deck_eq hm g (k • x) hψ.continuousAt eψ wψ,deck_eq hm k x hφ.continuousAt eφ wφ,
    (d'.hasFDerivAt.comp _ d.hasFDerivAt).fderiv,eφ]
  rfl

def deckEquiv (g : Twisted m r) (x : Labelled m r) : (Ω).K.E ≃L[ℝ] (Ω).K.E where
  __ := deckDirection hm g x
  invFun := deckDirection hm g⁻¹ (g • x)
  left_inv v := by
    change deckDirection hm g⁻¹ (g • x) (deckDirection hm g x v) = v
    rw [← deck_mul,inv_mul_cancel,deck_one]
  right_inv v := by
    change deckDirection hm g x (deckDirection hm g⁻¹ (g • x) v) = v
    have e := deck_mul hm g g⁻¹ (g • x) v
    rw [mul_inv_cancel,deck_one,inv_smul_smul] at e
    exact e.symm
  continuous_invFun := (deckDirection hm g⁻¹ (g • x)).continuous


end LeanK6.Divisibility.RootForms
end
