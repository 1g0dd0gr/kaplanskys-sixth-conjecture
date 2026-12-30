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

public import LeanK6.Rigidity.Cohomology.Geometry.SNCTangent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Parallel sections on invariant open subsets of one fixed ambient
space. The deck group and its coefficient action do not change as the
open set varies. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Set Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

variable {Γ X V : Type*} [Group Γ] [TopologicalSpace X]
  [AddCommGroup V] [Module ℂ V]
  (e : Rotation Γ X) (ρ : Γ →* (V ≃ₗ[ℂ] V))

theorem Rotation.undo (g : Γ) (x : X) : e.move g⁻¹ (e.move g x) = x := by
  rw [←e.mul,mul_inv_cancel,e.one]

def Rotation.restricted {s : Set X} (h : Stable e s) : Rotation Γ ↥s where
  move g := (e.move g).subtype fun x =>
    ⟨fun hx => h g hx,fun hx => by
      have a := h g⁻¹ hx
      rw [e.undo] at a
      exact a⟩
  one x := Subtype.ext (e.one x.val)
  mul g t x := Subtype.ext (e.mul g t x.val)

theorem Rotation.restricted_apply {s : Set X} (h : Stable e s) (g : Γ) (x : ↥s) :
    (e.restricted h).move g x = ⟨e.move g x.val,h g x.property⟩ := rfl

abbrev ParallelOn (s : Set X) (h : Stable e s) := Parallel (e.restricted h) ρ

theorem parallelOn_iff {s : Set X} (h : Stable e s) (f : LocallyConstant ↥s V) :
    (∀ g x, f ((e.restricted h).move g x) = (ρ g).symm (f x)) ↔
    ∀ g (x : ↥s), f ⟨e.move g x.val,h g x.property⟩ = (ρ g).symm (f x) := Iff.rfl

def restrictParallelOn {s t : Set X} (hs : Stable e s) (ht : Stable e t) (j : t ⊆ s) :
    ParallelOn e ρ s hs → ParallelOn e ρ t ht := by
  intro f
  let k : C(↥t,↥s) := ⟨fun x => ⟨x.val,j x.property⟩,continuous_subtype_val.subtype_mk _⟩
  refine ⟨LocallyConstant.comap k f.val,?_⟩
  intro g x
  change f.val (k ((e.restricted ht).move g x)) = (ρ g).symm (f.val (k x))
  rw [show k ((e.restricted ht).move g x) = (e.restricted hs).move g (k x) from Subtype.ext rfl]
  exact f.property g (k x)

theorem restrictParallelOn_apply {s t : Set X} (hs : Stable e s) (ht : Stable e t)
    (j : t ⊆ s) (f : ParallelOn e ρ s hs) (x : t) :
    (restrictParallelOn e ρ hs ht j f).val x = f.val ⟨x.val,j x.property⟩ := rfl

theorem restrictParallelOn_refl {s : Set X} (h : Stable e s) (f : ParallelOn e ρ s h) :
    restrictParallelOn e ρ h h (subset_refl s) f = f :=
  Subtype.ext (LocallyConstant.ext fun _ => rfl)

theorem restrictParallelOn_trans {s t u : Set X} (hs : Stable e s) (ht : Stable e t)
    (hu : Stable e u) (j : t ⊆ s) (k : u ⊆ t) (f : ParallelOn e ρ s hs) :
    restrictParallelOn e ρ ht hu k (restrictParallelOn e ρ hs ht j f) =
      restrictParallelOn e ρ hs hu (k.trans j) f :=
  Subtype.ext (LocallyConstant.ext fun _ => rfl)

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end

/-! The ambient Kummer power is an open quotient and its fibers are
exactly the orbits of a fixed rotation action. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas
open Set Filter Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 140000
set_option linter.unusedSectionVars false

variable (J : Type) {Z : Type*} [TopologicalSpace Z] (r : ℕ) [NeZero r]

def ambientRotation : LocalCochains.Rotation (Labels J r) (Poly J false × Z) where
  move g := (polyMove r J false g).prodCongr (.refl Z)
  one w := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact one_mul _
    · rfl
  mul g h w := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      change (g i).val.val * (h i).val.val * (w.1 i).val =
        (h i).val.val * ((g i).val.val * (w.1 i).val)
      rw [mul_left_comm,mul_assoc]
    · rfl

theorem ambient_continuous : Continuous (tangentDisk J (Z:=Z) r) :=
  (tangentDisk J r).continuous

theorem ambient_open : IsOpenMap (tangentDisk J (Z:=Z) r) :=
  (polyMap_open r J false).prodMap
    (show IsOpenMap (id : Z → Z) from fun s h => by simpa only [Set.image_id] using! h)

theorem ambient_onto : Function.Surjective (tangentDisk J (Z:=Z) r) := by
  rintro ⟨x,z⟩
  obtain ⟨y,rfl⟩ := polyMap_onto r J false x
  exact ⟨(y,z),rfl⟩

theorem ambient_quotient : IsQuotientMap (tangentDisk J (Z:=Z) r) :=
  (ambient_open J r).isQuotientMap (ambient_continuous J r) (ambient_onto J r)

theorem ambient_orbit (x y : Poly J false × Z) :
    tangentDisk J r y = tangentDisk J r x ↔
      ∃ g, (ambientRotation J (Z:=Z) r).move g x = y := by
  constructor
  · intro h
    have he := congrArg Prod.fst h.symm
    have ht := congrArg (fun w : Poly J false × Z => w.2) h.symm
    obtain ⟨g,hg⟩ := (polyMap_orbit r J false x.1 y.1).mp he
    exact ⟨g,Prod.ext hg ht⟩
  · rintro ⟨g,hg⟩
    have he := (polyMap_orbit r J false x.1 y.1).mpr ⟨g,congrArg Prod.fst hg⟩
    have ht := congrArg (fun w : Poly J false × Z => w.2) hg
    exact (Prod.ext he ht : tangentDisk J r x = tangentDisk J r y).symm

theorem ambient_move_eq (g : Labels J r) (x : Poly J false × Z) :
    tangentDisk J r ((ambientRotation J r).move g x) = tangentDisk J r x :=
  (ambient_orbit J r _ _).mpr ⟨g,rfl⟩

theorem ambient_stable (O : Set (Poly J false × Z)) :
    LocalCochains.Stable (ambientRotation J r) ((tangentDisk J r) ⁻¹' O) := by
  intro g x hx
  change tangentDisk J r ((ambientRotation J r).move g x) ∈ O
  rw [ambient_move_eq]
  exact hx

theorem tangentRotation_restricted (O : Set (Poly J false × Z)) :
    (ambientRotation J r).restricted (ambient_stable J r O) = tangentRotation J r O := rfl

section ParallelOn
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Labels J r →* (V ≃ₗ[ℂ] V))

abbrev AmbientParallel (O : Set (Poly J false × Z)) :=
  LocalCochains.ParallelOn (ambientRotation J r) ρ ((tangentDisk J r) ⁻¹' O) (ambient_stable J r O)

def tangentParallelIdentify (O : Set (Poly J false × Z)) :
    LocalCochains.Parallel (tangentRotation J r O) ρ ≃ AmbientParallel J r ρ O :=
  Equiv.refl _

def tangentZeroIdentify (O : Set (Poly J false × Z)) :
    LocalCochains.ZeroCocycle (tangentRotation J r O) ρ ≃ AmbientParallel J r ρ O :=
  (LocalCochains.zeroCocycleEquiv (tangentRotation J r O) ρ).symm.trans
    (tangentParallelIdentify J r ρ O)

def ambientRestrict {O O' : Set (Poly J false × Z)} (j : O' ⊆ O) :
    AmbientParallel J r ρ O → AmbientParallel J r ρ O' :=
  LocalCochains.restrictParallelOn (ambientRotation J r) ρ (ambient_stable J r O)
    (ambient_stable J r O') (preimage_mono j)

theorem ambientRestrict_apply {O O' : Set (Poly J false × Z)} (j : O' ⊆ O)
    (f : AmbientParallel J r ρ O) (x : TangentWindow J r O') :
    (ambientRestrict J r ρ j f).val x = f.val ⟨x.val,j x.property⟩ := rfl

variable [Fintype J] [LocallyPathConnectedSpace Z] [SimplyConnectedSpace Z]
  {I : Type*} (D : Atlas.Charts (Poly J true × Z) (V ≃ₗ[ℂ] V) I)
  (o : Poly J true × Z) (T : Gauge D (tangentPower J r) o)

def tangentParallelOn (O : Set (Poly J false × Z)) (op : IsOpen O) :
    FlatSection D (TangentBase J O) ≃ AmbientParallel J r (tangentRep J r D o T) O :=
  (tangentSections J r O D o T op).trans
    (tangentParallelIdentify J r (tangentRep J r D o T) O)

theorem tangentParallelOn_cochains (O : Set (Poly J false × Z)) (op : IsOpen O) :
    (tangentCochains J r O D o T op).trans
      (tangentZeroIdentify J r (tangentRep J r D o T) O) = tangentParallelOn J r D o T O op := by
  apply Equiv.ext
  intro s
  change (tangentParallelIdentify J r (tangentRep J r D o T) O)
    ((LocalCochains.zeroCocycleEquiv _ _).symm ((LocalCochains.zeroCocycleEquiv _ _) _)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem tangentParallelOn_natural {O O' : Set (Poly J false × Z)}
    (op : IsOpen O) (op' : IsOpen O') (j : O' ⊆ O) (s : FlatSection D (TangentBase J O)) :
    ambientRestrict J r (tangentRep J r D o T) j (tangentParallelOn J r D o T O op s) =
      tangentParallelOn J r D o T O' op' (tangentRestrictFlat J D j s) := by
  apply Subtype.ext
  exact congrArg Subtype.val (tangentSections_natural J r D o T op op' j s)

end ParallelOn
end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
