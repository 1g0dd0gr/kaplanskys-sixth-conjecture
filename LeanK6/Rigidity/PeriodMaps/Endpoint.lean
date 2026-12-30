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

public import LeanK6.ColoredSpheres.RelativeHomology.Germs
public import LeanK6.Rigidity.PeriodMaps.Four

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A based peripheral loop consists of an access path, a constant isotropy loop and the
reverse path. The choice of primitive contributes a common translation at both ends.
-/
noncomputable section
open Module TensorProduct LinearMap HopfAlgebra Coalgebra
namespace LeanK6.PeriodMaps.Unpack
open LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000
universe u v
variable {k : Type u} {B : Type v} [Field k] [Ring B] [Algebra k B]
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres Braid.RibbonOperators InvariantIntegral
variable {J : Type*} [Ring J] [HopfAlgebra k J] (τ : J →ₐ[k] Module.End k B)

open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Pentagon
open scoped unitInterval
variable {L : Type*} [Field L] [Algebra k L] {Ω : Type*}
  (D : Form I (Payload k B 3 →ₗ[k] L) Ω)
  (μ : Integral k J) (positive : Set B)
variable {G X Ω' : Type*} [Group G] [AddCommGroup X] [Module k X]
  (w : Period k G (Dual k X)) (ρ : G →* Module.End k X) (γ : Bool → G)
  (a : X →ₗ[k] Payload k B 3) (F : Form I (X →ₗ[k] L) Ω')

def evaluate (x : X) : (X →ₗ[k] L) →+ L where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

def toward : ∀ b : Bool, Path (0:I) (if b then 1 else 0)
  | false => Path.refl _
  | true => standard

def shiftAlong {i j : I} (p : Path i j) (f : X →ₗ[k] L) : X →ₗ[k] L :=
  Form.read F p + f

def around (o : X →ₗ[k] L) (b : Bool) (z : X →ₗ[k] L) : X →ₗ[k] L :=
  o + shiftAlong F (toward b)
    ((shiftAlong F (toward b).symm (z - o)).comp (ρ ((γ b)⁻¹)))

theorem around_apply (o : X →ₗ[k] L) (b : Bool) (z : X →ₗ[k] L) (x : X) :
    around ρ γ F o b z x =
      (Form.read F (toward b) x + o x) -
        (Form.read F (toward b) (ρ ((γ b)⁻¹) x) + o (ρ ((γ b)⁻¹) x)) +
          z (ρ ((γ b)⁻¹) x) := by
  simp only [around,shiftAlong,Form.read_reverse,LinearMap.add_apply,LinearMap.sub_apply,comp_apply,LinearMap.neg_apply]
  abel

def Inertia (o : X →ₗ[k] L) : Prop :=
  ∀ b z x, around ρ γ F o b z x =
    algebraMap k L (w.b (γ b) x) + z (ρ ((γ b)⁻¹) x)

def Tracks : Prop :=
  ∀ x, Form.Compare D F (probe (a x)) (evaluate x) standard standard

/-- A constant isotropy path contributes no translation. Removing the
single affine origin simultaneously normalizes the two endpoint loops. -/
theorem based_ends (D : Form I (Dual k (Payload k B 3)) Ω)
    (F : Form I (Dual k X) Ω')
    (hw : w.T = Adjoint.dualAction ρ) (o : Dual k X)
    (ho : Inertia w ρ γ F o) (h : Tracks D a F) :
    w.b (γ false) = o - w.T (γ false) o ∧
    w.b (γ true) = ((Form.read D standard).comp a + o) -
      w.T (γ true) ((Form.read D standard).comp a + o) := by
  have he (b : Bool) (x : X) :
      w.b (γ b) x =
        (Form.read F (toward b) x + o x) -
        (Form.read F (toward b) (ρ ((γ b)⁻¹) x) + o (ρ ((γ b)⁻¹) x)) :=
    add_right_cancel ((ho b 0 x).symm.trans (around_apply ρ γ F o b 0 x))
  constructor
  · ext x
    have h0 : Form.read F (toward false) = 0 :=
      congrArg Multiplicative.toAdd (F.read_refl (0 : I))
    rw [he, h0, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, zero_add, hw]
    rfl
  · ext x
    have h1 (y : X) : Form.read D standard (a y) = Form.read F (toward true) y :=
      (h y).eq _ _ _ _ _ _
    rw [he, ← h1, ← h1, hw]
    rfl

end LeanK6.PeriodMaps.Unpack

namespace LeanK6.PeriodMaps.Canonical
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.ColoredSpheres.Bar Atlas Pentagon Unpack
open scoped LeanK6.ColoredSpheres.Bar unitInterval

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {J : Type*} [Ring J] [HopfAlgebra k J]
  {X : Type} [AddCommGroup X] [Module k X] {G : Type*} [Group G]
  {Ω : Type*} (τ : J →ₐ[k] Module.End k B) (T : Crossing k J)
  (D : Form I (Dual k (Payload k B 3)) Ω) (r : ℕ)
  (q : Period k G (Dual k X))

def peripheral (f : Four.Framed r →* G) : Bool → G
  | false => f (Four.zero r)
  | true => f (Four.one r)

structure IntervalSlice where
  ρ : G →* Module.End k X
  dual : q.T = Adjoint.dualAction ρ
  f : Four.Framed r →* G
  onto : Function.Surjective f
  a : X →ₗ[k] Payload k B 3
  mark : ∀ i x, a (ρ (f (Four.rotation r i)) x) = a x
  fixed : ∀ x, a x ∈ invSpace (tensorAct τ 3)
  turns : ∀ b x, a (ρ (peripheral r f b) x) = actAt τ T b (a x)
  charts : Type
  F : Form I (Dual k X) charts
  iso : ∃ o, Inertia q ρ (peripheral r f) F o ∧
    ∀ i, q.b (f (Four.rotation r i)) = o - q.T (f (Four.rotation r i)) o
  trace : Tracks D a F

def normalPeriod (o : Dual k X) : Period k G (Dual k X) where
  T := q.T
  b g := q.b g - (o - q.T g o)
  cross g h := by
    rw [q.cross, map_mul, mul_apply_eq_comp, map_sub, map_sub]
    abel

theorem interval_normal (s : IntervalSlice τ T D r q) :
    ∃ o : Dual k X,
      (normalPeriod q o).b (s.f (Four.zero r)) = 0 ∧
      (normalPeriod q o).b (s.f (Four.one r)) =
        (Form.read D standard).comp s.a -
          q.T (s.f (Four.one r)) ((Form.read D standard).comp s.a) ∧
      ∀ i, (normalPeriod q o).b (s.f (Four.rotation r i)) = 0 := by
  obtain ⟨o, h, hm⟩ := s.iso
  obtain ⟨h₀, h₁⟩ := based_ends q s.ρ (peripheral r s.f) s.a D s.F s.dual o h s.trace
  refine ⟨o, ?_, ?_, fun i => sub_eq_zero.mpr (hm i)⟩
  · exact sub_eq_zero.mpr h₀
  · change q.b (peripheral r s.f true) - (o - q.T (peripheral r s.f true) o) = _
    rw [h₁, map_add]
    simp only [peripheral]
    abel

end LeanK6.PeriodMaps.Canonical
end
