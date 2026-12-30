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

public import LeanK6.Rigidity.PeriodForms.Maps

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

open LeanK6.Statements.Slices

variable {s t}

def pullForm (f : Cover.Map A B) (hf : theory.Alg s t f) (w : B.space → B.space → E)
    (x : A.space) (v : s.K.E) : E :=
  differential t w (f.map x) (direction (s:=s) (t:=t) (f:=f.map) hf x v)

theorem pullForm_eq (f : Cover.Map A B) (hf : theory.Alg s t f)
    (ρ : B.group →* End ℂ E) (ss : Semisimple ρ) (c : H1 ρ) (x : A.space) (v : s.K.E) :
    pullForm f hf (t.form ρ c) x v =
      differential s (s.form (ρ.comp f.hom) (restrict ρ f.hom c)) x v :=
  (pull hf ρ ss c x v).symm

variable {u : Model N} (f : Cover.Map (A.prod D) N) (ρ : N.group →* End ℂ E)

theorem transport_forms (hf : ∀ d, theory.Alg s u (slice f d)) (ss : Semisimple ρ)
    (c : H1 ρ) (d d' : D.space) (γ : D.group)
    (he : ∀ x y, u.form ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (u.form ρ c ((slice f d).map x) ((slice f d).map y)))
    (x : A.space) (v : s.K.E) :
    pullForm (slice f d') (hf d') (u.form ρ c) x v =
      transport f ρ γ (pullForm (slice f d) (hf d) (u.form ρ c) x v) := by
  rw [pullForm_eq _ _ _ ss,pullForm_eq _ _ _ ss]
  apply (regular s _ (theory.semisimple (hf d) ρ ss) _).map (transport f ρ γ).toLinearMap
  intro p q
  exact (theory.pull (hf d') ρ ss c p q).trans ((he p q).trans
    (congrArg (transport f ρ γ) (theory.pull (hf d) ρ ss c p q).symm))

variable {r : Model D}

theorem lemma_4_1 (hf : theory.Alg (s.prod r) u f) (ss : Semisimple ρ)
    (c : H1 ρ) (d d' : D.space) (γ : D.group) (x : A.space) (v : s.K.E) :
    pullForm (slice f d') (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf d')
      (u.form ρ c) x v =
      transport f ρ γ (pullForm (slice f d) (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf d)
        (u.form ρ c) x v) :=
  transport_forms f ρ (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf) ss c d d' γ
    (Orbifold.lemma_4_1 f ρ theory (sA:=s) (sD:=r) (sN:=u) hf ss c d d' γ) x v

theorem fixed_slice {g : Cover.Map A N} (hg : theory.Alg s u g)
    (p : Period ℂ N.group E) (ss : Semisimple p.T) (hp : (p.pull g.hom).Principal)
    (x : A.space) (v : s.K.E) :
    pullForm g hg (u.form p.T (cls p)) x v = 0 := by
  rw [pullForm_eq _ _ _ ss,(restriction_zero p g.hom).mpr hp]
  apply (regular s _ (theory.semisimple hg p.T ss) _).zero_iff.mpr
  rw [map_zero]
  exact fun _ _ => rfl

theorem all_slices (hf : theory.Alg (s.prod r) u f)
    (p : Period ℂ N.group E) (ss : Semisimple p.T) (x₀ : A.space) (y₀ : D.space)
    (ha : ((p.pull f.hom).pull (MonoidHom.inl A.group D.group)).Principal)
    (hd : ((p.pull f.hom).pull (MonoidHom.inr A.group D.group)).Principal) :
    (∀ (y : D.space) (x : A.space) (v : s.K.E),
      pullForm (slice f y) (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf y)
        (u.form p.T (cls p)) x v = 0) ∧
    (∀ (x : A.space) (y : D.space) (v : r.K.E),
      pullForm (slice (flip_product f) x) (theory.comp (g:=f) (theory.alg_right s r x) hf)
        (u.form p.T (cls p)) y v = 0) := by
  constructor
  · intro y x v
    refine (lemma_4_1 f p.T hf ss (cls p) y₀ y 1 x v).trans ?_
    rw [fixed_slice (slice_algebraic f theory (sA:=s) (sD:=r) (sN:=u) hf y₀) p ss ha,map_zero]
  · intro x y v
    have hv (a : A.space) : theory.Alg r u (slice (flip_product f) a) :=
      theory.comp (g:=f) (theory.alg_right s r a) hf
    refine (transport_forms (flip_product f) p.T hv ss (cls p) x₀ x 1
      (Orbifold.lemma_4_1_on_slices (flip_product f) p.T theory hv ss (cls p) x₀ x 1) y v).trans ?_
    rw [fixed_slice (hv x₀) p ss hd,map_zero]

end LeanK6.Divisibility.BoundaryRigidity.Tangent
end
