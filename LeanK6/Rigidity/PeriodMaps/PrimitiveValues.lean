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

public import LeanK6.Rigidity.PeriodMaps.Complementary
public import LeanK6.Rigidity.PeriodMaps.ConstantLabel
public import LeanK6.ColoredSpheres.RelativeHomology.EvaluationSpace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 6100
set_option synthInstance.maxHeartbeats 160000

/-! Primitive differences on paths and on scalar summands. Pairing a
canonical form against a flat unit uses the same direct sum argument as
the comparisons between complementary disks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module Atlas Cochain
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open scoped unitInterval

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
  (m : ℕ) (μ : Integral k J)
  {G X : Type} [Group G] [TopologicalSpace X]

local notation "P" => pieces C T m
local notation "M" => multiAction C T m

def onRow (d : Primitives M G X) (i : (P).index) (z : invSpace ((M).src i)) :
    X → k := fun t => d.values t i z

theorem descended_at (d : Primitives M G X) (i : (P).index) (z : invSpace ((M).src i))
    (s t : X) :
    ((descended C T m μ d).g s t).toAdd ((P).q i z.val) = onRow C T m d i z t :=
  liftAt_inv P μ (M).src (M).moves d.values d.compat (pieces_descend C T m) t i z

/-- Equality along a lifted edge, with the two origins chosen independently. -/
def edgeAgreement {Y : Type} [TopologicalSpace Y] {x x' : X} {y y' : Y}
    (f : X → k) (g : Y → k) (p : Path x x') (q : Path y y') : Prop :=
  ∀ s t, f (p s) - f (p t) = g (q s) - g (q t)

variable {H Y : Type} [Group H] [TopologicalSpace Y] {n : ℕ}

theorem compare_rows
    (d : Primitives M G X) (e : Primitives (multiAction C T n) H Y)
    (i : (P).index) (z : invSpace ((M).src i))
    (j : (pieces C T n).index) (w : invSpace ((multiAction C T n).src j))
    {x x' : X} {y y' : Y} (p : Path x x') (q : Path y y')
    (a : (P).total) (ha : a = (P).q i z.val)
    (b : (pieces C T n).total) (hb : b = (pieces C T n).q j w.val)
    (eq : edgeAgreement (onRow C T m d i z) (onRow C T n e j w) p q) :
    Form.Compare (descended C T m μ d) (descended C T n μ e) (value k a) (value k b) p q := by
  subst a b
  intro t l l' _ _
  apply Filter.Eventually.of_forall
  intro s
  change ((descended C T m μ d).g l (p s)).toAdd ((P).q i z.val) -
      ((descended C T m μ d).g l (p t)).toAdd ((P).q i z.val) =
    ((descended C T n μ e).g l' (q s)).toAdd ((pieces C T n).q j w.val) -
      ((descended C T n μ e).g l' (q t)).toAdd ((pieces C T n).q j w.val)
  rw [descended_at, descended_at, descended_at, descended_at]
  exact eq s t

section Evaluation

variable {E : Type} [AddCommGroup E] [Module k E]
  {Γ : Type*} [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
  (u : Period k Γ (Dual k V))
  {r : ℕ} (p : Period k (Four.Framed r) (Dual k E))
  (L : H1 p.T →ₗ[k] I → Dual k E) (z : E)

def atVector : Dual k E →ₗ[k] k where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def alongVector : (I → Dual k E) →ₗ[k] I → k where
  toFun f t := f t z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pairing with a vector fixed by the restricted transport. -/
structure ScalarSection where
  a : Canonical.FlatCoefficient u r
  equiv : ∀ g f, atVector z (p.T g f) = a.scalar.T g (atVector z f)
  reading : ∀ g, a.scalar.b g = atVector z (p.b g)
  lift : H1 a.scalar.T →ₗ[k] I → k
  shear : ∀ x y,
    (L x, lift (y + Canonical.mapH p.T a.scalar.T (atVector z) equiv x)) =
    (L x, lift y + alongVector z (L x))

theorem ScalarSection.paired (c : ScalarSection u p L z) :
    c.lift (cls c.a.scalar) = alongVector z (L (cls p)) := by
  have eq := Canonical.natural_of_direct_sum L c.lift
    (Canonical.mapH p.T c.a.scalar.T (atVector z) c.equiv) (alongVector z) c.shear (cls p)
  rw [Canonical.prism_linear p c.a.scalar (atVector z) c.equiv 0
    (fun g => by rw [map_zero, sub_zero, add_zero, c.reading])] at eq
  exact eq

local notation "P₄" => bundles C T
local notation "M₄" => multiAction C T 3

theorem paired_germ (d : Complementary M₄ r) (i : (P₄).index)
    (x : invSpace ((M₄).src i)) (c : ScalarSection u (d.p i) (d.L i) x) :
    Canonical.labelGerm (k:=k) («B»:=DiskAlg C T)
      (descended C T 3 μ d) u r ((P₄).q i x.val) := by
  refine ⟨c.a, c.lift, ?_⟩
  rw [c.paired]
  intro t l l' _ _
  apply Filter.Eventually.of_forall
  intro s
  change ((descended C T 3 μ d).g l (Pentagon.standard s)).toAdd ((P₄).q i x.val) -
      ((descended C T 3 μ d).g l (Pentagon.standard t)).toAdd ((P₄).q i x.val) =
    onRow C T 3 d i x (Pentagon.standard s) - onRow C T 3 d i x (Pentagon.standard t)
  rw [descended_at, descended_at]

end Evaluation
end LeanK6.PeriodMaps.Family
