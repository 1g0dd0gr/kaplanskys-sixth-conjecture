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

public import LeanK6.Rigidity.PeriodForms.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 7000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open Cochain Canonical Elliptic Module
open Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.BoundaryRigidity.Tangent
variable {A B D N : Cover} (s : Model A) (t : Model B)
    {E F : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]

variable {s t} {u : Model N}

theorem pull_through {f : Cover.Map B N} (hf : theory.Alg t u f)
    {g : Cover.Map A B} (hg : theory.Alg s t g)
    (ρ : N.group →* End ℂ E) (ss : Semisimple ρ) (c : H1 ρ)
    (x : A.space) (v : s.K.E) :
    pullForm g hg (t.form (ρ.comp f.hom) (restrict ρ f.hom c)) x v =
      pullForm (f.comp g) (theory.comp hg hf) (u.form ρ c) x v := by
  rw [pullForm_eq _ _ _ (theory.semisimple hf ρ ss),pullForm_eq _ _ _ ss]
  congr 2
  ext x y
  exact (theory.pull hg _ (theory.semisimple hf ρ ss) _ x y).trans
    ((theory.pull hf ρ ss c _ _).trans (theory.pull (theory.comp hg hf) ρ ss c x y).symm)

variable (s t)

theorem left_at (w : (A.prod B).space → (A.prod B).space → E)
    (x : A.space) (y : B.space) (v : s.K.E) :
    pullForm (A.left B y) (theory.alg_left s t y) w x v =
      differential (s.prod t) w (x,y) (in₁ s.K.E t.K.E v) := by
  let i := (in₁ s.K.E t.K.E).restrictScalars ℝ
  have he := differential_direction (s:=s) (t:=s.prod t) (f:=(A.left B y).map)
    (s.hol_left t y) x i.contDiff.contDiffAt (map_zero i)
    (Eventually.of_forall fun z => by
      change (s.K.c x z,y) = (s.K.c x z,t.K.c y 0)
      rw [t.K.centre]) w v
  rw [i.hasFDerivAt.fderiv] at he
  exact he

theorem right_at (w : (A.prod B).space → (A.prod B).space → E)
    (x : A.space) (y : B.space) (v : t.K.E) :
    pullForm (A.right B x) (theory.alg_right s t x) w y v =
      differential (s.prod t) w (x,y) (in₂ s.K.E t.K.E v) := by
  let i := (in₂ s.K.E t.K.E).restrictScalars ℝ
  have he := differential_direction (s:=t) (t:=s.prod t) (f:=(A.right B x).map)
    (s.hol_right t x) y i.contDiff.contDiffAt (map_zero i)
    (Eventually.of_forall fun z => by
      change (x,t.K.c y z) = (s.K.c x 0,t.K.c y z)
      rw [s.K.centre]) w v
  rw [i.hasFDerivAt.fderiv] at he
  exact he

theorem sum_of_axes (w : (A.prod B).space → (A.prod B).space → E)
    (a : ∀ y x v, pullForm (A.left B y) (theory.alg_left s t y) w x v = 0)
    (b : ∀ x y v, pullForm (A.right B x) (theory.alg_right s t x) w y v = 0)
    (p : (A.prod B).space) (v : (s.prod t).K.E) :
    differential (s.prod t) w p v = 0 := by
  obtain ⟨x,y⟩ := p
  have left (z : s.K.E) := (left_at s t w x y z).symm.trans (a y x z)
  have right (z : t.K.E) := (right_at s t w x y z).symm.trans (b x y z)
  have e := two_split (G₁:=s.K.E) (G₂:=t.K.E) v
  rw [← e,map_add,left,right,add_zero]

theorem class_zero_of_slices (ρ : (A.prod B).group →* End ℂ E)
    (hρ : Semisimple ρ) (c : H1 ρ)
    (a : ∀ y x v, pullForm (A.left B y) (theory.alg_left s t y) ((s.prod t).form ρ c) x v = 0)
    (b : ∀ x y v, pullForm (A.right B x) (theory.alg_right s t x) ((s.prod t).form ρ c) y v = 0) :
    c = 0 :=
  class_zero_of_differential ρ hρ c (sum_of_axes s t _ a b)

theorem from_fixed_slices (f : Cover.Map (A.prod B) N)
    (hf : theory.Alg (s.prod t) u f)
    (p : Period ℂ N.group E) (ss : Semisimple p.T) (x₀ : A.space) (y₀ : B.space)
    (ha : ((p.pull f.hom).pull (MonoidHom.inl A.group B.group)).Principal)
    (hd : ((p.pull f.hom).pull (MonoidHom.inr A.group B.group)).Principal) :
    (p.pull f.hom).Principal := by
  obtain ⟨a,b⟩ := all_slices f hf p ss x₀ y₀ ha hd
  apply (restriction_zero p f.hom).mp
  refine class_zero_of_slices s t _ (theory.semisimple hf p.T ss) _ ?_ ?_
  · intro y x v
    exact (pull_through hf (theory.alg_left s t y) _ ss (cls p) x v).trans (a y x v)
  · intro x y v
    exact (pull_through hf (theory.alg_right s t x) _ ss (cls p) y v).trans (b x y v)

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
