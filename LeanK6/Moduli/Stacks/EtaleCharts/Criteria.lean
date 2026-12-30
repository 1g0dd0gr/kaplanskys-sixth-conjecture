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

public import LeanK6.Moduli.Stacks.EtaleCharts.Polynomial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

def Affine.tangent (X : Affine) (x : X.C) : Set (X.I → ℂ) :=
  {v | ∀ j, PolynomialData.jac (X.eqn j) x.val v = 0}

structure Equations (X : Affine) (x : X.C) where
  K : Type
  [finite : Fintype K]
  row : K → X.J
  den : MvPolynomial X.I ℂ
  nonzero : PolynomialData.value den x.val ≠ 0
  coeff : X.J → K → MvPolynomial X.I ℂ
  factor : ∀ j, den * X.eqn j = ∑ k, coeff j k * X.eqn (row k)

attribute [instance] Equations.finite

namespace Equations

variable {X : Affine} {x : X.C} (q : Equations X x)

def system (y : X.I → ℂ) : q.K → ℂ :=
  fun k => PolynomialData.value (X.eqn (q.row k)) y

def jacobian (v : X.I → ℂ) : q.K → ℂ :=
  fun k => PolynomialData.jac (X.eqn (q.row k)) x.val v

end Equations

structure StandardSmooth (X : Affine) (n : ℕ) (x : X.C) where
  eqs : Equations X x
  index : Fin n → X.I
  invertible : Function.Bijective (fun v : X.I → ℂ => (v ∘ index, eqs.jacobian v))

def Smooth (X : Affine) (n : ℕ) : Prop := ∀ x : X.C, Nonempty (StandardSmooth X n x)

def Etale {X Y : Affine} (f : Regular X Y) : Prop :=
  ∀ x : X.C, Set.BijOn (f.jacobian x.val) (X.tangent x) (Y.tangent (f.map x))

structure EtaleInverse {X Y : Affine} (f : Regular X Y) (x : X.C) where
  e : OpenPartialHomeomorph X.C Y.C
  source : x ∈ e.source
  value : (e : X.C → Y.C) = f.map
  g : (Y.I → ℂ) → X.I → ℂ
  smooth : ∀ y ∈ e.target, ContDiffAt ℂ ∞ g y.val
  eq : ∀ y ∈ e.target, (e.symm y).val = g y.val

namespace EtaleInverse

variable {X Y : Affine} {f : Regular X Y} {x : X.C} (w : EtaleInverse f x)

theorem target : f.map x ∈ w.e.target :=
  by simpa only [w.value] using w.e.map_source w.source

theorem centre : w.e.symm (f.map x) = x :=
  by simpa only [w.value] using w.e.left_inv w.source

theorem left {u : X.C} (hu : u ∈ w.e.source) : w.e.symm (f.map u) = u :=
  by simpa only [w.value] using w.e.left_inv hu

theorem right {y : Y.C} (hy : y ∈ w.e.target) : f.map (w.e.symm y) = y :=
  by simpa only [w.value] using w.e.right_inv hy

end EtaleInverse

end LeanK6.Divisibility.Algebraic
end
