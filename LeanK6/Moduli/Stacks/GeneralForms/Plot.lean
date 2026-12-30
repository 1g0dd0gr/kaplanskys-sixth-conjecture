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

public import LeanK6.Moduli.Stacks.GeneralForms.Calculus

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

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]
variable {V W : Type}

structure Plot (A : Type) [Groupoid.{0} A] (V : Type) where
  pt : V → A
  edge : ∀ x y, pt x ⟶ pt y
  refl : ∀ x, edge x x = 𝟙 _
  comp : ∀ x y z, edge x y ≫ edge y z = edge x z

namespace Plot

variable (p : Plot A V)

def map (F : A ⥤ B) : Plot B V where
  pt x := F.obj (p.pt x)
  edge x y := F.map (p.edge x y)
  refl x := by rw [p.refl,F.map_id]
  comp x y z := by rw [← F.map_comp,p.comp]

def reparam (g : W → V) : Plot A W where
  pt x := p.pt (g x)
  edge x y := p.edge (g x) (g y)
  refl x := p.refl (g x)
  comp x y z := p.comp (g x) (g y) (g z)

variable (E : LocalSystem A) (b : E.Z)

def potential (x y : V) : E.fiber (p.pt x) := b.val _ _ (p.edge x y)

theorem based (x : V) : p.potential E b x x = 0 := by
  rw [potential,p.refl,E.cocycle_id]

theorem add (x y z : V) :
    p.potential E b x z = p.potential E b x y + E.T (p.edge x y) (p.potential E b y z) := by
  unfold potential
  rw [← p.comp x y z,b.property]

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def RegularAt (x : V) := Regular (p.potential E b x) x

def form (x : V) : RealMap V (E.fiber (p.pt x)) := derivative (p.potential E b x) x

theorem recenter (x y : V) (h : p.RegularAt E b y) :
    Regular (p.potential E b x) y ∧
      ∀ v, derivative (p.potential E b x) y v = E.T (p.edge x y) (p.form E b y v) :=
  Regular.post h _ _ (Eventually.of_forall (p.add E b x y))

theorem curve (x : V) (h : p.RegularAt E b x)
    {γ : ℝ → V} {v : V} (hx : γ 0 = x) (hd : HasDerivAt γ v 0) :
    HasValue (fun t => p.potential E b x (γ t)) (p.form E b x v) :=
  Regular.value h hx hd

theorem line (x v : V) (h : p.RegularAt E b x) :
    HasValue (fun t : ℝ => p.potential E b x (x + t • v)) (p.form E b x v) := by
  refine p.curve E b x h (γ := fun t : ℝ => x + t • v) (by simp) ?_
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem pre (g : W → V) (x : W) (h : p.RegularAt E b (g x)) (hd : DifferentiableAt ℝ g x) :
    (p.reparam g).RegularAt E b x ∧ ∀ v,
      (p.reparam g).form E b x v = p.form E b (g x) (fderiv ℝ g x v) :=
  Regular.pre h rfl hd

theorem post {L : LocalSystem A} (P : E.Flat L) (x : V) (h : p.RegularAt E b x) :
    p.RegularAt L (P.pushZ b) x ∧ ∀ v,
      p.form L (P.pushZ b) x v = P.app (p.pt x) (p.form E b x v) :=
  Regular.map h (P.app (p.pt x)) (Eventually.of_forall fun _ => rfl)

theorem zero_iff (h : ∀ x, p.RegularAt E b x) :
    (∀ x v, p.form E b x v = 0) ↔ ∀ x y, p.potential E b x y = 0 := by
  constructor
  · intro hz x y
    let f := fun t => coords _ (p.potential E b x t)
    have d : Differentiable ℝ f := fun z => (p.recenter E b x z (h z)).1
    have c : ∀ z, fderiv ℝ f z = 0 := by
      intro z
      apply ContinuousLinearMap.ext
      intro v
      unfold f
      rw [← coordinates,(p.recenter E b x z (h z)).2,hz,map_zero,map_zero]
      rfl
    exact ((coords _).injective (is_const_of_fderiv_eq_zero d c y x)).trans (p.based E b x)
  · intro hz x v
    rw [form,show p.potential E b x = fun _ => 0 from funext (hz x)]
    exact derivative_const 0 _ _

end Plot

end LeanK6.Divisibility.GeneralForms
end
