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

public import LeanK6.Moduli.RootStacks.Atlases.Differential
public import LeanK6.Rigidity.BoundaryForms.Forms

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

variable {x y z : Room m r}

def rotateBy (x y : Room m r) (a : x.base ⟶ y.base) :
    Directions m r ≃L[ℝ] Directions m r :=
  deckEquiv hm (Room.code x y a).val y.label

theorem rotate_id (v : Directions m r) : rotateBy x x (𝟙 _) v = v := by
  change deckDirection hm (Room.code x x (𝟙 _)).val x.label v = _
  rw [Room.code_one,deck_one]

theorem rotate_comp (a : x.base ⟶ y.base) (b : y.base ⟶ z.base) (v : Directions m r) :
    rotateBy x z (a ≫ b) v = rotateBy x y a (rotateBy y z b v) := by
  change deckDirection hm (Room.code x z (a ≫ b)).val z.label v = _
  rw [Room.code_mul,deck_mul,(Room.code y z b).property]
  rfl

theorem change_line {p q : C(ℝ,Labelled m r)} (u : Twisted m r)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), u • q t = p t)
    {v : Directions m r} (k : Line hm q v) : Line hm p (deckDirection hm u (q 0) v) := by
  obtain ⟨ξ,hξ,eξ,wξ⟩ := k
  obtain ⟨φ,hφ,eφ,wφ⟩ := deck_hol hm u (q 0)
  have t : Tendsto ξ (𝓝 0) (𝓝 0) := by simpa only [eξ] using hξ.continuousAt.tendsto
  rw [deck_eq hm u (q 0) hφ.continuousAt eφ wφ]
  have d : DifferentiableAt ℝ φ (ξ 0) := by
    rw [eξ]
    exact (hφ.differentiableAt (by simp)).restrictScalars ℝ
  have a := d.hasFDerivAt.comp_hasDerivAt 0 hξ
  rw [eξ] at a
  refine ⟨φ ∘ ξ,a,by simp [eξ,eφ],?_⟩
  filter_upwards [wξ,h,t.eventually wφ] with s hs he ht
  rw [← he,hs,ht,h.self_of_nhds]
  rfl

theorem family_change (f g : C(ℝ, Room m r)) (a : ∀ t, (f t).base ⟶ (g t).base)
    (ha : Continuous fun t => (⟨_,_,a t⟩ : Arrows m r)) {v : Directions m r}
    (h : Line hm (Room.labels g) v) :
    Line hm (Room.labels f) (rotateBy (f 0) (g 0) (a 0) v) := by
  refine change_line (q:=Room.labels g) (p:=Room.labels f) (v:=v) (Room.code (f 0) (g 0) (a 0)).val ?_ h
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (Room.local_code f g a ha) 0] with t ht
  rw [← ht]
  exact (Room.code (f t) (g t) (a t)).property

theorem square_vector {A : Type} [Groupoid.{0} A] (E : LocalSystem A) {x y t u : A}
    {q : x ⟶ y} {p : t ⟶ u} {f : x ⟶ t} {g : y ⟶ u} (h : q ≫ g = f ≫ p)
    (v : E.fiber y) : E.parallel f (E.T q v) = E.T p (E.parallel g v) := by
  apply (E.parallel p).injective
  rw [← E.parallel_comp,← h,E.parallel_comp,E.parallel_T,E.parallel_T]

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

def Equivariant (w : Field E) : Prop :=
  ∀ (x y : Room m r) (a : x.base ⟶ y.base) (v : Directions m r),
    w x (rotateBy x y a v) = E.T (jump a) (w y v)

include ss in
theorem equivariant : Equivariant E (form E c) := by
  intro x y a v
  rw [form_apply,form_apply]
  have h := all_paths x y (jump a)
  rw [path_jump,← to_model] at h
  have e := transition hm _ (to_admissible.semisimple E ss) (E.pullH toCurves c)
    _ x.label y.label (Room.code x y a).property v
  exact (congrArg (E.parallel (x:=toCurves.obj (rootPoint x.label.proj)) (shift x)) e).trans
    (square_vector E h _)

theorem harmonic :
    ∃! w : Field E, Equivariant E w ∧ Differentiates E ((canonical m r).lift E ss c) w :=
  ⟨form E c,⟨equivariant E ss c,differentiates E ss c⟩,fun w h => unique E ss c w h.2⟩

end LeanK6.Divisibility.RootSpace
end

