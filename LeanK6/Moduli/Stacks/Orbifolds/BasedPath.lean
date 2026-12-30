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

public import LeanK6.Rigidity.PeriodMaps.BasedRestriction
public import LeanK6.Moduli.Stacks.Orbifolds.CanonicalForms
public import LeanK6.Moduli.Stacks.Orbifolds.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Point
open CategoryTheory LeanK6.PeriodMaps Harmonic Canonical Cochain

variable {A : Cover} (h : Theory) (s : h.Str A)

def periodForms : CanonicalForms (Point A) where
  Form E := E.Z
  representative E ss := (canonical h s).lift E ss
  push P := P.pushZ
  natural := fun P ss tt a => (canonical h s).natural P ss tt a

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def liftedPeriod (ρ : A.group →* Module.End ℂ V) (ss : Semisimple ρ) (c : H1 ρ) :
    (frame A ρ).Z := by
  refine ⟨fun x _ p => h.form s ρ c (finish p) x.lift,?_⟩
  intro x y z p q
  change h.form s ρ c (finish (p ≫ q)) x.lift =
    h.form s ρ c (finish p) x.lift + ρ (label p) (h.form s ρ c (finish q) y.lift)
  rw [finish_comp,← sub_eq_iff_eq_add',h.form_sub s ρ ss]
  exact form_deck h s ρ ss c (label p) (finish q) y.lift

theorem liftedPeriod_apply (ρ : A.group →* Module.End ℂ V) (ss : Semisimple ρ)
    (c : H1 ρ) (x y : A.space) :
    (liftedPeriod h s ρ ss c).val _ _ (edge (⟨y⟩ : Point A) ⟨x⟩ 1) = h.form s ρ c x y := by
  change h.form s ρ c ((1 : A.group) • x) y = _
  rw [one_smul]

variable {G : Type} [Group G]

def classifying (G : Type) [Group G] : Cover where
  group := G
  space := Unit
  act := { smul := fun _ _ => (), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }

def basedMap (A : Cover) (f : A.group →* G) : Cover.Map A (classifying G) where
  hom := f
  map _ := ()
  equiv _ _ := rfl

theorem based_pull (ρ : G →* Module.End ℂ V) (f : A.group →* G)
    (ss : Semisimple (ρ.comp f)) (c : H1 ρ) :
    liftedPeriod h s (ρ.comp f) ss (Cochain.restrict ρ f c) =
      (periodForms h s).representative ((frame (classifying G) ρ).pull (map (basedMap A f)))
        (frame_semisimple (N:=A) (ρ.comp f) ss)
        ((frame (classifying G) ρ).pullH (map (basedMap A f)) (frameH (N:=classifying G) ρ c)) := by
  apply Subtype.ext
  funext x y p
  change h.form s (ρ.comp f) (Cochain.restrict ρ f c) (finish p) x.lift =
    integral h s ((frame (classifying G) ρ).pull (map (basedMap A f)))
      ((frame (classifying G) ρ).pullH (map (basedMap A f)) (frameH (N:=classifying G) ρ c)) p
  unfold integral
  rw [pull_class,frame_restrict]
  rfl

variable {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    {u : Period ℂ G V} {a : BasedRestriction u A.group X} {b : BasedRestriction u A.group Y}
    {v : Y →ₗ[ℂ] X} (k : Comparison a b (MonoidHom.id A.group) v)

def comparisonPath : map (basedMap A b.f) ⟶ map (basedMap A a.f) where
  app _ := edge _ _ k.path⁻¹
  naturality {x y} p := by
    change b.f (label p) * k.path⁻¹ = k.path⁻¹ * a.f (label p)
    rw [eq_inv_mul_iff_mul_eq,← mul_assoc,mul_inv_eq_iff_eq_mul]
    exact (k.loops (label p)).symm

theorem based_transport (sa : Semisimple (u.T.comp a.f)) (sb : Semisimple (u.T.comp b.f))
    (x y : A.space) :
    h.form s (u.T.comp a.f) (Cochain.restrict u.T a.f (cls u)) x y =
      u.T k.path (h.form s (u.T.comp b.f) (Cochain.restrict u.T b.f (cls u)) x y) := by
  let E := frame (classifying G) u.T
  have e := (periodForms h s).along (F:=map (basedMap A b.f)) (G:=map (basedMap A a.f))
    E (frameH (N:=classifying G) u.T (cls u))
    (frame_semisimple (N:=A) (u.T.comp b.f) sb) (frame_semisimple (N:=A) (u.T.comp a.f) sa)
    (based_pull h s u.T b.f sb (cls u)) (based_pull h s u.T a.f sa (cls u)) (comparisonPath k)
  rw [← liftedPeriod_apply h s _ sa,← liftedPeriod_apply h s _ sb]
  have m := congrArg (fun z : (frame A (u.T.comp a.f)).Z =>
    z.val _ _ (edge (⟨y⟩ : Point A) ⟨x⟩ 1)) e
  change _ = u.T k.path⁻¹⁻¹ _ at m
  rwa [inv_inv] at m

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

theorem block_period (a : BasedRestriction u A.group X) (sa : Semisimple (u.T.comp a.f))
    (ta : Semisimple a.T) (x y : A.space) :
    h.form s a.T (cls a.period) x y =
      a.fiber (h.form s (u.T.comp a.f) (Cochain.restrict u.T a.f (cls u)) x y) :=
  LeanK6.Statements.Slices.lemma_4_1_flat h s _ _ a.fiber a.flat sa ta _ _ a.pull_class.symm x y

include k in
theorem comparison_form (sa : Semisimple (u.T.comp a.f)) (sb : Semisimple (u.T.comp b.f))
    (ta : Semisimple a.T) (tb : Semisimple b.T) (x y : A.space) :
    h.form s a.T (cls a.period) x y = v (h.form s b.T (cls b.period) x y) := by
  rw [block_period h s a sa ta,block_period h s b sb tb,based_transport h s k sa sb]
  exact k.parallel _

end LeanK6.Divisibility.Orbifold.Point
end
