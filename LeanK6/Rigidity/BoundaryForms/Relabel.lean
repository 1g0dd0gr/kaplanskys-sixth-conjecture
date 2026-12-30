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

public import LeanK6.Rigidity.BoundaryForms.Filling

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
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct

theorem flat_class {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Twisted m r →* End ℂ V) (τ : Twisted m r →* End ℂ W) (j : V →ₗ[ℂ] W)
    (hj : ∀ g x, j (ρ g x) = τ g (j x)) (a : H1 ρ) :
    (flat hm ρ τ j hj).pushH (descend hm ρ a) = descend hm τ (Canonical.mapH ρ τ j hj a) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)

variable {k : (pieces C T m).index} (hk : hits C T m (tally p) k) (c' : Arrival C T p m k)
    (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf k)
    (hf : f ∈ (pieces C T m).moves i k)
local notation "M" => dualMove (multiAction C T m) f hf


theorem matching :
    ∃ (g : colored p) (K : Canonical.Comparison (restriction D c hi) (restriction D c' hk)
      (MonoidHom.id (Twisted m r)) M), K.path = law.push g⁻¹ := by
  obtain ⟨v,g,hv,hg,eq⟩ := c.joined c' f hf
  refine ⟨g,{path := law.push g⁻¹, loops := fun x => ?_, parallel := fun η => ?_},rfl⟩
  · obtain ⟨e,hb⟩ := track_blocks C T m i k p.length v hv (hit_length m hi)
    refine D.cylinder (wordBand m hk) (wordBand m hi) (MonoidHom.id _) (fun d y => ?_) g hg x
    have h₁ := DFunLike.congr_fun (Blockwise.band (r := r)
      (Blockwise.mono hb) (word_cuts C T hi.1 (hit_length m hi))) y
    have h₂ := DFunLike.congr_fun (band_congr (r := r) (word_cuts C T hi.1 (hit_length m hi))
      (word_cuts C T hk.1 (hit_length m hk)) fun j _ => e j) y
    exact congrArg (D.at d) (h₁.trans h₂)
  · change c.fiber.toLinearMap.dualMap (u.T (law.push g⁻¹) η) =
      M (c'.fiber.toLinearMap.dualMap η)
    rw [law.read]
    apply LinearMap.ext
    intro x
    change η (artinOf C T p (g⁻¹)⁻¹ (c.fiber x)) = η (c'.fiber _)
    rw [inv_inv,eq]

theorem matching_flat (g : Twisted m r) (x : Dual ℂ (invSpace ((multiAction C T m).src k))) :
    M ((restriction D c' hk).T g x) = (restriction D c hi).T g (M x) := by
  obtain ⟨_,K,_⟩ := matching D hi c hk c' f hf
  exact K.intertwines (surj_fiber D c' hk) g x

def relabel : (arrival D hm hk c').Flat (arrival D hm hi c) :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hk
  flat hm _ _ M (matching_flat D hi c hk c' f hf)

theorem relabel_class : (relabel D hm hi c hk c' f hf).pushH (arrivalClass D hm hk c') =
    arrivalClass D hm hi c := by
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  have := fiber_finite (C:=C) (T:=T) (p:=p) m hk
  obtain ⟨_,K,_⟩ := matching D hi c hk c' f hf
  exact (flat_class hm _ _ M (matching_flat D hi c hk c' f hf)
    (cls (restriction D c' hk).period)).trans (congrArg (descend hm (restriction D c hi).T)
    (prism_linear (restriction D c' hk).period (restriction D c hi).period M
      (matching_flat D hi c hk c' f hf) _ K.prism))

theorem relabel_periods :
    arrivalPeriods D sem hm hi c =
      (relabel D hm hi c hk c' f hf).pushZ (arrivalPeriods D sem hm hk c') := by
  change (rootCanonical hm).lift (arrival D hm hi c) (arrival_semisimple D sem hm hi c)
    (arrivalClass D hm hi c) = _
  rw [← relabel_class D hm hi c hk c' f hf]
  exact (rootCanonical hm).natural _ (arrival_semisimple D sem hm hk c') _ _

include sem in
theorem relabel_field (x : Labelled m r) (v : (stack r hm).K.E) :
    arrivalField D hm hi c x v =
      (relabel D hm hi c hk c' f hf).app _ (arrivalField D hm hk c' x v) := by
  unfold arrivalField
  rw [← relabel_class D hm hi c hk c' f hf]
  exact atLift_push hm _ (arrival_semisimple D sem hm hk c') (arrival_semisimple D sem hm hi c) _ x v


end LeanK6.Divisibility.RootForms
end
