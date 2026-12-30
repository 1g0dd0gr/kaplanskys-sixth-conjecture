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

public import LeanK6.Moduli.Stacks.EtaleCharts.Equations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

structure Frame (X : Affine) (n : ℕ) (x : X.C) where
  eqs : Equations X x
  coord : (X.I → ℂ) → CoordSpace n
  centre : coord x.val = 0
  regular : ContDiff ℂ ω coord
  submersion : Function.Surjective (fderiv ℂ eqs.system x.val)
  tangent : Set.BijOn (fderiv ℂ coord x.val) (X.tangent x) univ

variable {X Y : Affine} {n m : ℕ} {x : X.C}

namespace StandardSmooth

variable (s : StandardSmooth X n x)

def linear : (X.I → ℂ) →L[ℂ] CoordSpace n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (s.index i)))

theorem linear_tangent : Set.BijOn s.linear (X.tangent x) univ :=
  (bijOn_univ.mpr
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).symm.bijective).comp s.projection

def frame : Frame X n x where
  eqs := s.eqs
  coord v := s.linear v - s.linear x.val
  centre := sub_self _
  regular := s.linear.contDiff.sub contDiff_const
  submersion := s.surjective
  tangent := by
    rw [fderiv_sub_const,ContinuousLinearMap.fderiv]
    exact s.linear_tangent

end StandardSmooth

def Smooth.frame (h : Smooth X n) (p : X.C) : Frame X n p :=
  (Classical.choice (h p)).frame

namespace Etale

variable {f : Regular X Y} (h : Etale f)
include h

theorem tangent (p : X.C) :
    BijOn (fderiv ℂ f.ambient p.val) (X.tangent p) (Y.tangent (f.map p)) := by
  have e : (fderiv ℂ f.ambient p.val : (X.I → ℂ) → (Y.I → ℂ)) = f.jacobian p.val :=
    funext (f.derivative p.val)
  rw [e]
  exact h p

def pull (h : Etale f) (hx : Smooth X n) (d : Frame Y m (f.map x)) : Frame X m x where
  eqs := (hx.frame x).eqs
  coord := d.coord ∘ f.ambient
  centre := d.centre
  regular := d.regular.comp f.ambient_contDiff
  submersion := (hx.frame x).submersion
  tangent := by
    rw [fderiv_comp _ (d.regular.differentiable (by simp) _)
      (f.contDiff.differentiable (by simp) _)]
    exact d.tangent.comp (h.tangent x)

end Etale

namespace Frame

variable (d : Frame X n x)

def full (u : X.I → ℂ) : CoordSpace n × (d.eqs.K → ℂ) :=
  (d.coord u,d.eqs.system u)

theorem full_regular : ContDiff ℂ ω d.full := d.regular.prodMk d.eqs.smooth

theorem full_centre : d.full x.val = (0,0) :=
  Prod.ext d.centre (d.eqs.system_zero x)

def differential : (X.I → ℂ) →L[ℂ] CoordSpace n × (d.eqs.K → ℂ) :=
  (fderiv ℂ d.coord x.val).prod (fderiv ℂ d.eqs.system x.val)

theorem invertible : Function.Bijective d.differential := by
  constructor
  · intro u v h
    have eq : fderiv ℂ d.eqs.system x.val (u-v) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.snd h))
    have e : fderiv ℂ d.coord x.val (u-v) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.fst h))
    exact sub_eq_zero.mp (d.tangent.injOn (d.eqs.dker.mpr eq)
      (d.eqs.dker.mpr (map_zero _)) (e.trans (map_zero _).symm))
  · rintro ⟨z,a⟩
    obtain ⟨u,hu⟩ := d.submersion a
    obtain ⟨v,hv,h⟩ := d.tangent.surjOn (mem_univ (z - fderiv ℂ d.coord x.val u))
    refine ⟨v+u,Prod.ext ?_ ?_⟩
    · exact (map_add _ v u).trans ((congrArg (· + fderiv ℂ d.coord x.val u) h).trans (sub_add_cancel _ _))
    · change fderiv ℂ d.eqs.system x.val (v+u) = a
      rw [map_add,d.eqs.dker.mp hv,zero_add,hu]

def linear : (X.I → ℂ) ≃L[ℂ] CoordSpace n × (d.eqs.K → ℂ) :=
  (LinearEquiv.ofBijective d.differential.toLinearMap d.invertible).toContinuousLinearEquiv

theorem derivative : HasFDerivAt d.full (d.linear : (X.I → ℂ) →L[ℂ] _) x.val :=
  (d.regular.differentiable (by simp) x.val).hasFDerivAt.prodMk
    ((d.eqs.smooth (d:=1)).differentiable one_ne_zero x.val).hasFDerivAt

end Frame

end LeanK6.Divisibility.Algebraic
end
