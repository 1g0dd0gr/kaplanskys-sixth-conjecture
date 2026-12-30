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

public import LeanK6.Moduli.Stacks.EtaleCharts.LocalChart
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff

namespace PolynomialData
open MvPolynomial

variable {I : Type} [Fintype I] (p : MvPolynomial I ℂ)

def value (x : I → ℂ) : ℂ := aeval x p

def jac (x v : I → ℂ) : ℂ := ∑ i, aeval x (pderiv i p) * v i

theorem smooth {d : ℕ∞ω} : ContDiff ℂ d (value p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : value (C a) = fun _ : I → ℂ => a := funext fun _ => by simp [value]
    rw [e]
    exact contDiff_const
  | add p q hp hq =>
    have eq : value (p+q) = value p + value q :=
      funext fun x => map_add (aeval x) p q
    rw [eq]
    exact hp.add hq
  | mul_X p i hp =>
    have eq : value (p * X i) = value p * (fun z => z i) := by
      ext z
      simp only [value,map_mul,aeval_X,Pi.mul_apply]
    rw [eq]
    exact hp.mul (contDiff_apply ℂ (fun _ : I => ℂ) i)

theorem diff (x : I → ℂ) : DifferentiableAt ℂ (value p) x :=
  (smooth (d := 1) p).differentiable one_ne_zero x

theorem jac_C (a : ℂ) (x v : I → ℂ) : jac (C a) x v = 0 := by
  simp [jac]

theorem jac_add (q : MvPolynomial I ℂ) (x v : I → ℂ) :
    jac (p+q) x v = jac p x v + jac q x v := by
  simp only [jac,map_add,add_mul,Finset.sum_add_distrib]

theorem jac_mul (q : MvPolynomial I ℂ) (x v : I → ℂ) :
    jac (p*q) x v = value p x * jac q x v + value q x * jac p x v := by
  simp only [jac,value,pderiv_mul,map_add,map_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]
  rw [add_comm]
  simp only [mul_left_comm]

theorem jac_X (i : I) (x v : I → ℂ) : jac (X i) x v = v i := by
  classical
  rw [jac,Finset.sum_eq_single i]
  · simp [pderiv_X]
  · intro j _ h
    simp [pderiv_X,h.symm]
  · simp

theorem jac_sum {J : Type} (q : J → MvPolynomial I ℂ) (s : Finset J) (x v : I → ℂ) :
    jac (∑ j ∈ s, q j) x v = ∑ j ∈ s, jac (q j) x v := by
  simp only [jac,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem derivative (x v : I → ℂ) : fderiv ℂ (value p) x v = jac p x v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have eq : value (C a) = Function.const (I → ℂ) a := by
      ext u
      simp [value]
    rw [eq,fderiv_const,jac_C]
    rfl
  | add p q hp hq =>
    have eq : value (p+q) = value p + value q :=
      funext fun z => map_add (aeval z) p q
    rw [eq,fderiv_add (diff p x) (diff q x),jac_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    have eq : value (p * X i) = value p * value (X i) :=
      funext fun z => map_mul (aeval z) p (X i)
    have a : value (X i) = (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : I => ℂ) i) :=
      funext fun z => aeval_X z i
    rw [eq,fderiv_mul (diff p x) (diff (X i) x),jac_mul,jac_X,a,ContinuousLinearMap.fderiv]
    change _ + x i * fderiv ℂ (value p) x v = _
    rw [hp]
    rfl

end PolynomialData

namespace Regular

variable {X Y : Affine} (f : Regular X Y)

theorem ambient_contDiff {d : ℕ∞ω} : ContDiff ℂ d f.ambient :=
  contDiff_pi.mpr (fun j => PolynomialData.smooth (f.pol j))

theorem contDiff : ContDiff ℂ ∞ f.ambient := f.ambient_contDiff

theorem continuous : Continuous f.map :=
  (f.contDiff.continuous.comp continuous_subtypeVal).subtype_mk _

def jacobian (x v : X.I → ℂ) : Y.I → ℂ := fun j => PolynomialData.jac (f.pol j) x v

theorem derivative (x v : X.I → ℂ) : fderiv ℂ f.ambient x v = f.jacobian x v := by
  funext j
  have h := fderiv_apply (f.contDiff.differentiable (by simp) x) j
  exact (congrArg (fun L : (X.I → ℂ) →L[ℂ] ℂ => L v) h.symm).trans
    (PolynomialData.derivative (f.pol j) x v)

end Regular

end LeanK6.Divisibility.Algebraic
end
