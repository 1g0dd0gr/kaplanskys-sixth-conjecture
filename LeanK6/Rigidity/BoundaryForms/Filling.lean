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
public import LeanK6.Rigidity.BoundaryForms.Lemma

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
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

namespace Slots

variable {m r : ℕ} [NeZero r] (β : ℕ → ℕ)

def origin (m r : ℕ) [NeZero r] : Parameters β m r := fun j =>
  rootPoint (show Labelled (size β j.val.val) r from
    ((spheres r).exists_point (size β j.val.val) j.property).some).proj

theorem joined (d d' : Parameters β m r) : Nonempty (d ⟶ d') := by
  have h (j : Slot β m) : Nonempty (d j ⟶ d' j) := by
    obtain ⟨x,hx⟩ := labelled_surj (rootValue (d j))
    obtain ⟨y,hy⟩ := labelled_surj (rootValue (d' j))
    exact ⟨eqToHom (congrArg rootPoint hx.symm) ≫ (root_paths j.property x y).symm 1 ≫
      eqToHom (congrArg rootPoint hy)⟩
  exact ⟨fun j => (h j).some⟩

end Slots

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)


abbrev Complements (C : ι → Label ℂ J) (T : Crossing ℂ J) (m : ℕ)
    (i : (pieces C T m).index) (r : ℕ) [NeZero r] := Slots.Parameters (cut C T m i) m r

def centralFamily (r : ℕ) [NeZero r] : Gluing (Complements C T m i r) hm (arity hm hi)
    (centralHom hi r) :=
  Slots.complete r hm (centralCuts hi) (cut_zero C T m i) (by
    have he := cut_lt C T m i hi.1 m (m+1) (by omega) le_rfl
    rw [cut_last,hit_length m hi] at he ⊢
    omega)

local notation "Ω" => stack r hm
local notation "D₀" => Complements C T m i r
local notation "U" => centralFamily hm hi r

def centralSlice (d : D₀) : Central hm hi r := (U).slice d

theorem central_path {d d' : D₀} (γ : d ⟶ d') {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    (orderedPeriods D sem hm hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d')) =
      (orderedSystem D hm hi c).parallel ((U).total.map (𝟙 x ×ₘ γ))
        ((orderedPeriods D sem hm hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d))) :=
  (U).period_transport (orderedSystem D hm hi c)
    (semisimple _ _ (ordered_semisimple D sem c)) (orderedClass D hm hi c) γ b

include sem in
theorem central_tangent {d d' : D₀} (γ : d ⟶ d') (x : Labelled m r) (v : (Ω).K.E) :
    atLift hm ((orderedSystem D hm hi c).pull ((U).slice d').base)
      ((orderedSystem D hm hi c).pullH ((U).slice d').base (orderedClass D hm hi c)) x v =
    (orderedSystem D hm hi c).parallel ((U).total.map (𝟙 (rootPoint x.proj) ×ₘ γ))
      (atLift hm ((orderedSystem D hm hi c).pull ((U).slice d).base)
        ((orderedSystem D hm hi c).pullH ((U).slice d).base (orderedClass D hm hi c)) x v) :=
  (U).tangent_transport (orderedSystem D hm hi c)
    (semisimple _ _ (ordered_semisimple D sem c)) (orderedClass D hm hi c) γ x v

theorem central_inertia (d : D₀) (γ : d ⟶ d) {x y : (rootAtlas m r).Orb} (b : x ⟶ y) :
    (orderedSystem D hm hi c).parallel ((U).total.map (𝟙 x ×ₘ γ))
      ((orderedPeriods D sem hm hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d))) =
    (orderedPeriods D sem hm hi c).val _ _ ((U).total.map (b ×ₘ 𝟙 d)) :=
  (central_path D sem hm hi c γ b).symm

theorem central_key (d : D₀) (x : Labelled m r) (g : Twisted m r) :
    let F := centralSlice hm hi d
    orderedMark D c (root_loops (arity hm hi) (F.lift x)
      (Groupoid.inv (F.compare x) ≫ F.base.map ((root_loops hm x).symm g) ≫ F.compare x)) =
    (restriction D c hi).f g := by
  intro F
  have h := F.paths x x ((root_loops hm x).symm g)
  exact (congrArg (orderedMark D c) h).trans
    ((congrArg (fun z => orderedMark D c (centralHom hi r z)) ((root_loops hm x).apply_symm_apply g)).trans
      (ordered_restrict D hi c g))


end LeanK6.Divisibility.RootForms
end
