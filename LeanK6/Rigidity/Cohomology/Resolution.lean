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

public import LeanK6.Rigidity.Cohomology.Shift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
From a flabby resolution to its sequences of cocycles, and back.
The injective case furnishes a resolution for computing right derived
direct images on the filtered space.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived.FlabbySteps

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

section Auxiliary
variable {C : Type*} [Category C] [Abelian C]
  {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (i : D ⟶ E)
  (h : f ≫ g = 0)

theorem exact_post_mono [Mono i] :
    (ShortComplex.mk f g h).Exact ↔
      (ShortComplex.mk f (g ≫ i) (by rw [← Category.assoc, h, zero_comp])).Exact := by
  let a : ShortComplex.mk f g h ⟶ ShortComplex.mk f (g ≫ i) (by
      rw [← Category.assoc, h, zero_comp]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := i }
  exact ShortComplex.exact_iff_of_epi_of_isIso_of_mono a

private theorem exact_of_g_eq {k : B ⟶ D} (hk : f ≫ k = 0)
    (e : g = k) (ex : (ShortComplex.mk f k hk).Exact) : (ShortComplex.mk f g h).Exact := by
  subst k
  exact ex

theorem exact_pre_epi (k : B ⟶ D) (hf : Epi f)
    (w : k ≫ i = 0) (exact : (ShortComplex.mk k i w).Exact) :
    (ShortComplex.mk (f ≫ k) i (by simp [w])).Exact := by
  let a : ShortComplex.mk (f ≫ k) i (by simp [w]) ⟶ ShortComplex.mk k i w :=
    { τ₁ := f, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr exact

end Auxiliary

universe u
variable {X : Type u} [TopologicalSpace X]

section OfComplex

variable (A : Sh X) (B : ℕ → Sh X)
  (d : ∀ n : ℕ, B n ⟶ B (n+1)) (sq : ∀ n, d n ≫ d (n+1) = 0)
  (ι : A ⟶ B 0) (w : ι ≫ d 0 = 0) (m : Mono ι)
  (ex : (ShortComplex.mk ι (d 0) w).Exact)
  (pos : ∀ n, (ShortComplex.mk (d n) (d (n+1)) (sq n)).Exact)
  (fl : ∀ n, Flabby (B n))

def obj : ℕ → Sh X
  | 0 => A
  | n+1 => kernel (d (n+1))

def incl : ∀ n, obj A B d n ⟶ B n
  | 0 => ι
  | n+1 => kernel.ι (d (n+1))

def proj (n : ℕ) : B n ⟶ obj A B d (n+1) :=
  kernel.lift _ (d n) (sq n)

theorem proj_incl (n : ℕ) :
    proj A B d sq n ≫ incl A B d ι (n+1) = d n :=
  kernel.lift_ι _ _ _

include w in
theorem start_zero (n : ℕ) : incl A B d ι n ≫ d n = 0 := by
  cases n
  · exact w
  · exact kernel.condition _

include w in
theorem incl_proj (n : ℕ) :
    incl A B d ι n ≫ proj A B d sq n = 0 := by
  have : Mono (incl A B d ι (n+1)) := by
    unfold incl
    infer_instance
  rw [← cancel_mono (incl A B d ι (n+1)), Category.assoc, proj_incl, start_zero _ _ _ _ w,
    zero_comp]

include w ex in
theorem start_exact (n : ℕ) :
    (ShortComplex.mk _ _ (start_zero A B d ι w n)).Exact := by
  cases n with
  | zero => exact ex
  | succ n => exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)

include w ex pos m in
theorem steps_exact (n : ℕ) :
    (ShortComplex.mk _ _ (incl_proj A B d sq ι w n)).ShortExact := by
  have mn : Mono (incl A B d ι n) := by
    cases n
    · exact m
    · unfold incl; infer_instance
  have mn' : Mono (incl A B d ι (n+1)) := by unfold incl; infer_instance
  have ep : Epi (proj A B d sq n) :=
    (ShortComplex.exact_iff_epi_kernel_lift _).mp (pos n)
  apply ShortComplex.ShortExact.mk' _ mn ep
  rw [exact_post_mono _ _ (incl A B d ι (n+1))]
  exact exact_of_g_eq _ _ _ _ (proj_incl A B d sq ι n) (start_exact A B d ι w ex n)

def ofComplex : FlabbySteps X where
  Z := obj A B d
  B := B
  i := incl A B d ι
  p := proj A B d sq
  zero := incl_proj A B d sq ι w
  short := steps_exact A B d sq ι w m ex pos
  flabby := fl

include sq ι w m ex pos fl in
theorem acyclic_of_complex (U : Opens X) (n : ℕ) :
    AcyclicOn A U n ↔ ∀ t : Sec (B (n+1)) U, (d (n+1)).hom.app (op U) t = 0 →
      ∃ s : Sec (B n) U, (d n).hom.app (op U) s = t := by
  let R := ofComplex A B d sq ι w m ex pos fl
  have h := R.acyclic_iff_diff U n
  have e (k : ℕ) : R.d k = d k := proj_incl A B d sq ι k
  rw [e, e] at h
  exact h

end OfComplex

section Injectives

variable {A : Sh X} (I : InjectiveResolution A)

theorem exact_zero : (ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d).Exact :=
  ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork

def ofInjectives : FlabbySteps X :=
  ofComplex A I.cocomplex.X (fun n => I.cocomplex.d n (n+1)) I.complex_d_comp
    (I.ι.f 0) I.ι_f_zero_comp_complex_d (by infer_instance) (exact_zero I)
    I.exact_succ (fun n => injective_flabby _)

/-- Positive-degree acyclicity on a specified open, tested by lifting
cocycles of an arbitrary injective resolution there. -/
theorem acyclic_injective (U : Opens X) (n : ℕ) :
    AcyclicOn A U n ↔ ∀ t : Sec (I.cocomplex.X (n+1)) U,
      (I.cocomplex.d (n+1) (n+2)).hom.app (op U) t = 0 →
      ∃ s : Sec (I.cocomplex.X n) U, (I.cocomplex.d n (n+1)).hom.app (op U) s = t :=
  acyclic_of_complex A I.cocomplex.X (fun n => I.cocomplex.d n (n+1)) I.complex_d_comp
    (I.ι.f 0) I.ι_f_zero_comp_complex_d (by infer_instance) (exact_zero I)
    I.exact_succ (fun _ => injective_flabby _) U n

end Injectives

end LeanK6.PeriodMaps.Sphere.Geo.Derived.FlabbySteps
