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

public import LeanK6.Moduli.RootStacks.Atlases.Mapping

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

open Elliptic

theorem continuous_lift : Continuous F.lift := by
  exact NormalAction.Manifold.continuous (X:=NormalAction.labelledSpace r hm)
    (Y:=NormalAction.labelledSpace r hn) F.chart F.hol

theorem image_line {p : C(ℝ, Labelled m r)} {q : C(ℝ, Labelled n r)}
    (k : ∀ᶠ t in 𝓝 (0:ℝ), F.lift (p t) = q t)
    {v : Directions m r} (h : Line hm p v) : Line hn q (F.direction (p 0) v) := by
  obtain ⟨ξ,hξ,eξ,wξ⟩ := h
  obtain ⟨φ,hφ,eφ,wφ⟩ := F.hol (p 0)
  have : Subsingleton ((stack r hn).K.chart (F.lift (p 0))).G := inferInstanceAs (Subsingleton Unit)
  have e : F.direction (p 0) = fderiv ℝ φ 0 :=
    Tangent.direction_eq (s:=stack r hm) (t:=stack r hn) (f:=F.lift) F.hol (p 0)
      hφ.continuousAt eφ wφ
  have t : Tendsto ξ (𝓝 0) (𝓝 0) := by simpa only [eξ] using hξ.continuousAt.tendsto
  have d : DifferentiableAt ℝ φ (ξ 0) := by
    rw [eξ]
    exact (hφ.differentiableAt (by simp)).restrictScalars ℝ
  have a := d.hasFDerivAt.comp_hasDerivAt 0 hξ
  rw [eξ] at a
  rw [e]
  refine ⟨φ ∘ ξ,a,by simp [eξ,eφ],?_⟩
  filter_upwards [wξ,k,t.eventually wφ] with s hs he ht
  rw [← he,hs,ht,k.self_of_nhds]
  rfl

theorem chain (x y : Labelled m r) (g : Twisted m r) (e : g • y = x)
    (v : Directions m r) :
    F.direction x (deckDirection hm g y v) =
      deckDirection hn (f g) (F.lift y) (F.direction y v) := by
  obtain ⟨p,rfl,hp⟩ := exists_line hm y v
  let a : C(ℝ,Labelled m r) := ⟨fun t => g • p t,(continuous_const_smul g).comp p.continuous⟩
  let b : C(ℝ,Labelled n r) := ⟨_,(continuous_lift F).comp p.continuous⟩
  let c : C(ℝ,Labelled n r) := ⟨_,(continuous_lift F).comp a.continuous⟩
  have k := change_line (p:=a) (q:=p) g (Eventually.of_forall fun _ => rfl) hp
  have l := image_line F (p:=a) (q:=c) (Eventually.of_forall fun _ => rfl) k
  have j := image_line F (p:=p) (q:=b) (Eventually.of_forall fun _ => rfl) hp
  subst x
  exact line_unique l (change_line (p:=c) (q:=b) (f g) (Eventually.of_forall fun t =>
    (F.act g (p t)).symm) j)

theorem chain_changes (x y : Room m r) (a : x.base ⟶ y.base) (v : Directions m r) :
    F.direction x.label (rotateBy x y a v) =
      rotateBy (target F x) (target F y) (liftedChange F x y a) (F.direction y.label v) := by
  change _ = deckDirection hn (Room.code (target F x) (target F y) (liftedChange F x y a)).val
    (F.lift y.label) (F.direction y.label v)
  rw [lifted_code]
  exact chain F x.label y.label _ (Room.code x y a).property v

end LeanK6.Divisibility.RootSpace
end

