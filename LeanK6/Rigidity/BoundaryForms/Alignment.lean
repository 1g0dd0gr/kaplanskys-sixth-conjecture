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

public import LeanK6.Rigidity.BoundaryForms.Relabel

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

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk)) {m : ℕ} (hm : 2 ≤ m)
  {i : (pieces C T m).index} (hi : hits C T m (tally p) i)
variable (c : Arrival C T p m i)

local notation "Ω" => stack r hm
local notation "V" => Dual ℂ (invSpace (Label.act (wordOf C p)))

variable {k : (pieces C T m).index} (hk : hits C T m (tally p) k) (c' : Arrival C T p m k)
    (f : (pieces C T m).leaf i ≃ₗ[ℂ] (pieces C T m).leaf k)
    (hf : f ∈ (pieces C T m).moves i k)
local notation "M" => dualMove (multiAction C T m) f hf

local notation "Q" => LinearMap.range (quotientMap C T m i)
local notation "Q'" => LinearMap.range (quotientMap C T m k)
local notation "I" => uncutMap (quotientMap C T m i)
local notation "I'" => uncutMap (quotientMap C T m k)

include hf in
theorem same_quotient : Q = Q' := by
  let e := onInvEquiv _ _ f ((multiAction C T m).moves f hf)
  have w (x) : quotientMap C T m k (e x) = quotientMap C T m i x :=
    (pieces C T m).pass hf x.val
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨e x,w x⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,(w x).symm⟩

def align : Q ≃ₗ[ℂ] Q' where
  toFun x := ⟨x.val,by rw [← same_quotient f hf]; exact x.property⟩
  invFun y := ⟨y.val,by rw [same_quotient f hf]; exact y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem align_dual (z : Dual ℂ Q') :
    I ((align f hf).dualMap z) = M (I' z) := by
  refine LinearMap.ext (fun x => congrArg z (Subtype.ext ?_))
  exact ((pieces C T m).pass hf x.val).symm

variable {D hm hi hk}
    (A : Block D hm hi) (B : Block D hm hk)

include c c' in
theorem align_intertwines (g : Twisted m r) (v : Dual ℂ Q') :
    (align f hf).dualMap (B.ρ g v) = A.ρ g ((align f hf).dualMap v) := by
  apply uncutMap_injective (quotientMap C T m i)
  rw [align_dual,B.intertwines c',A.intertwines c,align_dual,matching_flat D hi c hk c' f hf]

def alignment : B.coefficients.Flat A.coefficients :=
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hi
  letI := fiber_finite (C:=C) (T:=T) (p:=p) m hk
  flat hm _ _ (align f hf).dualMap.toLinearMap
    (align_intertwines (anchorOf m hi) (anchorOf m hk) f hf A B)

theorem alignment_bijective (x : (rootAtlas m r).Orb) :
    Function.Bijective ((alignment f hf A B).app x) := (align f hf).dualMap.bijective

theorem alignment_square (x : (rootAtlas m r).Orb) (v : B.coefficients.fiber x) :
    (A.inclusion c).app x ((alignment f hf A B).app x v) =
      (relabel D hm hi c hk c' f hf).app x ((B.inclusion c').app x v) :=
  align_dual f hf v

include sem in
theorem alignment_cocycle : A.integral = (alignment f hf A B).pushZ B.integral := by
  let b := anchorOf (C:=C) (T:=T) (p:=p) m hi
  let b' := anchorOf (C:=C) (T:=T) (p:=p) m hk
  apply A.injective_periods b
  rw [← A.pull_periods sem b,relabel_periods D sem hm hi b hk b' f hf,B.pull_periods sem b']
  exact Subtype.ext (funext fun x => funext fun y => funext fun a =>
    (alignment_square b b' f hf A B x (B.integral.val x y a)).symm)

include sem in
theorem alignment_class : A.cl = (alignment f hf A B).pushH B.cl := by
  rw [← A.represents,alignment_cocycle sem f hf A B,← B.represents]
  rfl

include sem in
theorem alignment_tangent (x : Labelled m r) (v : (Ω).K.E) :
    A.value x v = (alignment f hf A B).app _ (B.value x v) := by
  unfold Block.value
  rw [alignment_class sem f hf A B]
  exact atLift_push hm _ B.semisimple A.semisimple _ x v


end LeanK6.Divisibility.RootForms
end
