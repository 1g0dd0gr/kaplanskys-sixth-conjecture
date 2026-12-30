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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical

variable {R U V W : Type} [CommRing R] [CommRing U] [CommRing V] [CommRing W]
  [Algebra R U] [Algebra R V] [Algebra R W]

variable (l : U →ₐ[R] W) (r : V →ₐ[R] W) (s : V →ₐ[R] R)

def difference : U × V →ₗ[R] W × R :=
  ((r.toLinearMap.comp (LinearMap.snd R U V)) -
    l.toLinearMap.comp (LinearMap.fst R U V)).prod
      (s.toLinearMap.comp (LinearMap.snd R U V))

@[simp] theorem difference_apply (z : U × V) :
    difference l r s z = (r z.2 - l z.1, s z.2) := rfl

theorem difference_constant (a : R) :
    difference l r s (algebraMap R U a, algebraMap R V a) = (0, a) := by
  simp

theorem acyclic_of_difference (h : Function.Bijective (difference l r s)) :
    Acyclic l r where
  constants u v e := by
    have E : difference l r s (u, v) =
        difference l r s (algebraMap R U (s v), algebraMap R V (s v)) := by
      rw [difference_constant, difference_apply]
      simp [e]
    exact ⟨s v, Prod.mk.inj (h.injective E)⟩
  coboundary w := by
    obtain ⟨⟨u,v⟩, e⟩ := h.surjective (w, 0)
    have H : r v - l u = w := congrArg Prod.fst e
    exact ⟨u, v, (sub_eq_iff_eq_add'.mp H)⟩

theorem difference_bijective_of_acyclic (h : Acyclic l r) :
    Function.Bijective (difference l r s) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨u, v⟩ e
    have h₁ : r v - l u = 0 := congrArg Prod.fst e
    have h₂ : s v = 0 := congrArg Prod.snd e
    obtain ⟨a, rfl, rfl⟩ := h.constants u v (sub_eq_zero.mp h₁).symm
    simp at h₂
    simp [h₂]
  · rintro ⟨w, a⟩
    obtain ⟨u, v, e⟩ := h.coboundary w
    refine ⟨(u, v) + (algebraMap R U (a - s v), algebraMap R V (a - s v)), ?_⟩
    rw [map_add, difference_constant, difference_apply]
    simp [e]

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
