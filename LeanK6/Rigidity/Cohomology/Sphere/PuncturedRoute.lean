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

public import LeanK6.Rigidity.Cohomology.Sphere.PrescribeGerms
public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedAssembly
public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedJet
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion


open Topology Filter

namespace Punctured

variable {m : ℕ}

structure PlaneMotion (x y : Ordered (m+1)) (F : PlaneFamily I) : Prop where
  start : F.move 0 = id
  target : ∀ i, F.move 1 (point x i) = point y i
  smooth : ∀ i, Centered (difference F (point x i))
  terminal : ∀ i, ∀ᶠ d in 𝓝 (0 : ℂ), difference F (point x i) 1 d =
    Centered.fractional (needle y i / needle x i) (bend x y i) d

namespace PlaneMotion

variable {x y : Ordered (m+1)} {F : PlaneFamily I}

theorem pole (h : PlaneMotion x y F) : ∃ k : Path (0 : ℂ) 0,
    ∀ t i, F.move t (point x i) ≠ k t := by
  obtain ⟨e,he⟩ := (F.bijective 1).2 0
  have hp : IsPathConnected (Set.range (point x))ᶜ :=
    (Set.finite_range _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have hb : (0 : ℂ) ∈ (Set.range (point x))ᶜ := by
    rintro ⟨i,hi⟩
    exact point_ne _ _ hi
  have hc : e ∈ (Set.range (point x))ᶜ := by
    rintro ⟨i,rfl⟩
    exact point_ne y i ((h.target i).symm.trans he)
  obtain ⟨a,ha⟩ := hp.joinedIn _ hb _ hc
  refine ⟨⟨⟨fun t => F.move t (a t),F.continuous.comp (continuous_id.prodMk a.continuous)⟩,
    ?_,?_⟩,fun t i => ?_⟩
  · change F.move 0 (a 0) = _
    rw [h.start,a.source,id_eq]
  · change F.move 1 (a 1) = _
    rwa [a.target]
  intro hi
  exact ha t ⟨i,(F.bijective t).1 hi⟩

theorem route (h : PlaneMotion x y F) :
    ∃ (a : Path x y) (k : Path (0 : ℂ) 0),
      (∀ t i, point (a t) i = F.move t (point x i) - k t) ∧
      ∀ t i, needle (a t) i / needle x i = Centered.coeff (difference F (point x i)) t := by
  obtain ⟨k,hk⟩ := h.pole
  let z := PathConnectedSpace.somePath (center x 0) (center y 0)
  have hp : IsPathConnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 0
  obtain ⟨u,hu⟩ := hp.joinedIn _ (show tangent x 0 ∈ _ from tangent_ne x 0)
    _ (show tangent y 0 ∈ _ from tangent_ne y 0)
  let P (t : I) (i : Fin m) := F.move t (point x i) - k t
  let W (t : I) (i : Fin m) := Centered.coeff (difference F (point x i)) t * needle x i
  have hP (t : I) : Function.Injective (P t) :=
    fun i j e => point_injective x ((F.bijective t).1 (sub_left_inj.mp e))
  have hn (t : I) (i : Fin m) : P t i ≠ 0 := sub_ne_zero.mpr (hk t i)
  have hw (t : I) (i : Fin m) : W t i ≠ 0 :=
    mul_ne_zero ((h.smooth i).coeff_ne t) (needle_ne _ _)
  have cp (i : Fin m) : Continuous (fun t => P t i) :=
    (F.continuous.comp (continuous_id.prodMk continuous_const)).sub k.continuous
  have cw (i : Fin m) : Continuous (fun t => W t i) :=
    (h.smooth i).coeff_cont.mul continuous_const
  let v (t : I) := assemble (z t) (u t) (P t) (W t) (hu t) (hP t) (hn t) (hw t)
  have cv : Continuous v := assemble_cont hu hP hn hw z.continuous u.continuous cp cw
  have v₀ : v 0 = x := by
    apply assemble_eq _ _ _ _ _ _ _ _ _ z.source u.source
    · intro i
      simp [P,h.start]
    intro i
    simp [W,(h.smooth i).coeff_start]
  have v₁ : v 1 = y := by
    apply assemble_eq _ _ _ _ _ _ _ _ _ z.target u.target
    · intro i
      simp [P,h.target]
    intro i
    exact (congrArg (· * needle x i) (Centered.coeff_of_fractional (h.terminal i))).trans
      (div_mul_cancel₀ _ (needle_ne _ _))
  refine ⟨⟨⟨v,cv⟩,v₀,v₁⟩,k,fun t i =>
    assemble_point _ _ _ _ (hu t) (hP t) (hn t) (hw t) i,fun t i => ?_⟩
  change needle (v t) i / needle x i = _
  simp only [v,assemble_needle,W,mul_div_cancel_right₀ _ (needle_ne _ _)]

end PlaneMotion

end Punctured


end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
