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

public import LeanK6.Moduli.RootStacks.Atlases.Motion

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

def frame (b : RootCurve m r) : Room m r :=
  let z := Room.left.choose b
  ⟨b,z.label,z.key,z.mem,z.iso ≫ eqToHom (Room.left.apply b)⟩

def action {b d : RootCurve m r} (a : b ⟶ d) : Directions m r ≃L[ℝ] Directions m r :=
  rotateBy (frame b) (frame d) a

def identify (x : Room m r) : Directions m r ≃L[ℝ] Directions m r :=
  rotateBy (frame x.base) x (𝟙 _)

theorem action_id (b : RootCurve m r) (v : Directions m r) : action (𝟙 b) v = v :=
  rotate_id (x:=frame b) v

theorem action_comp {b d e : RootCurve m r} (f : b ⟶ d) (g : d ⟶ e) (v : Directions m r) :
    action (f ≫ g) v = action f (action g v) :=
  rotate_comp (x:=frame b) (y:=frame d) (z:=frame e) f g v

theorem compatibility (x y : Room m r) (a : x.base ⟶ y.base) (v : Directions m r) :
    identify x (rotateBy x y a v) = action a (identify y v) := by
  unfold action identify
  rw [← rotate_comp,← rotate_comp,Category.id_comp,Category.comp_id]

theorem velocity_change (f g : C(ℝ, Room m r)) (a : ∀ t, (f t).base ⟶ (g t).base)
    (ha : Continuous fun t => (⟨_,_,a t⟩ : Arrows m r)) {v : Directions m r}
    (h : Line hm (Room.labels g) v) :
    ∃ w : Directions m r, Line hm (Room.labels f) w ∧
      identify (f 0) w = action (a 0) (identify (g 0) v) :=
  ⟨_,family_change f g a ha h,compatibility _ _ _ v⟩

variable (E : LocalSystem (atlas m r).Orb) (ss : E.Semisimple) (c : E.H)

abbrev OneForm := ∀ b : RootCurve m r, Tangent.RealMap (Directions m r) (E.fiber (point b))

def intrinsic : OneForm E := fun b => form E c (frame b)

def Invariant (w : OneForm E) : Prop :=
  ∀ {b d : RootCurve m r} (a : b ⟶ d) (v : Directions m r),
    w b (action a v) = E.T (jump a) (w d v)

def Derivative (z : E.Z) (w : OneForm E) : Prop :=
  ∀ (g : C(ℝ, Room m r)) (v : Directions m r), Line hm (Room.labels g) v →
    HasValue (Atlas.primitive (A:=atlas m r) E z (𝟭 _) (Room.bases g))
      (w (g 0).base (identify (g 0) v))

include ss

theorem invariant : Invariant E (intrinsic E c) :=
  fun {b d} a v => equivariant E ss c (frame b) (frame d) a v

theorem intrinsic_apply (x : Room m r) (v : Directions m r) :
    intrinsic E c x.base (identify x v) = form E c x v := by
  have h : jump (𝟙 x.base) = 𝟙 (point x.base) := (atlas m r).jump_id _
  exact (equivariant E ss c (frame x.base) x (𝟙 x.base) v).trans
    (by rw [h]; exact E.id _ _)

theorem intrinsic_derivative : Derivative E ((canonical m r).lift E ss c) (intrinsic E c) := by
  intro g v h
  rw [intrinsic_apply E ss]
  exact differentiates E ss c g v h

theorem derivative_unique (w : OneForm E) (h : Derivative E ((canonical m r).lift E ss c) w) :
    w = intrinsic E c := by
  funext b
  obtain ⟨x,rfl⟩ := Room.left.onto b
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := (identify x).surjective v
  obtain ⟨g,rfl,hg,_⟩ := Room.velocities x u 0
  exact (h g u hg).unique (intrinsic_derivative E ss c g u hg)

theorem harmonic_one_form :
    ∃! w : OneForm E, Invariant E w ∧ Derivative E ((canonical m r).lift E ss c) w :=
  ⟨intrinsic E c,⟨invariant E ss c,intrinsic_derivative E ss c⟩,
    fun w h => derivative_unique E ss c w h.2⟩

theorem form_zero : form E c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have q : E.pullH toCurves c = 0 :=
      (atLift_zero_iff hm _ (to_admissible.semisimple E ss) _).mp (fun p v => by
        apply (E.parallel (x:=toCurves.obj (rootPoint p.proj)) (shift (Room.home p))).injective
        rw [map_zero]
        exact (form_apply E c (Room.home p) v).symm.trans (by rw [h];rfl))
    exact (root_zero E ss c).mp (by rw [q,map_zero])
  · rintro rfl
    have h := (atLift_zero_iff hm _ (to_admissible.semisimple E ss)
      (E.pullH toCurves 0)).mpr (map_zero _)
    funext x
    refine LinearMap.ext fun v => ?_
    rw [form_apply,h,map_zero]
    rfl

theorem intrinsic_zero : intrinsic E c = 0 ↔ c = 0 := by
  rw [← form_zero E ss c]
  constructor
  · intro h
    funext x
    exact LinearMap.ext fun v => (intrinsic_apply E ss c x v).symm.trans (by rw [h];rfl)
  · intro h
    funext b
    exact congrFun h (frame b)

end LeanK6.Divisibility.RootSpace
end

