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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalEquations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

namespace NodeAlgebra
open Polynomial
variable (K : Type) [Field K]

theorem factors : relation (0 : K) = (X : K[X][X]) * (X - C X) := by
  rw [relation,map_zero,map_zero]
  ring

theorem reduced : IsReduced (Ring (0 : K)) := by
  constructor
  rintro a ⟨n,h⟩
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [← map_pow,AdjoinRoot.mk_eq_zero,factors] at h
  rw [AdjoinRoot.mk_eq_zero,factors]
  have hp (x : K[X]) (t : X - C x ∣ (X : K[X][X]) * (X - C X)) :
      p.eval x = 0 := by
    have r := dvd_iff_isRoot.mp (dvd_trans t h)
    rw [Polynomial.IsRoot,eval_pow] at r
    exact IsNilpotent.eq_zero ⟨n,r⟩
  have h₀ : (X : K[X][X]) ∣ p := by
    have t : X - C (0 : K[X]) ∣ p :=
      dvd_iff_isRoot.mpr (hp 0 (by rw [map_zero,sub_zero];exact dvd_mul_right _ _))
    rwa [map_zero,sub_zero] at t
  have h₁ := hp X (dvd_mul_left _ _)
  obtain ⟨u,rfl⟩ := h₀
  rw [eval_mul,eval_X] at h₁
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr ((mul_eq_zero.mp h₁).resolve_left X_ne_zero))

end NodeAlgebra

theorem model_reduced {K : Type} [Field K] (d : Data m K) (hm : 2 ≤ m)
    (q : Slot (Data.Field.reconstruct d)) :
    IsReduced (Coordinate hm (Components.adapted d) q) := by
  let P := model hm (Components.adapted d) q
  have : IsReduced P.Source := by
    cases q with
    | input i => exact inferInstanceAs (IsReduced (Polynomial K))
    | output => exact inferInstanceAs (IsReduced (Polynomial K))
    | node N =>
      change IsReduced (NodeAlgebra.Ring (Components.seam d N).t)
      rw [Components.t_zero]
      exact NodeAlgebra.reduced K
  exact inferInstanceAs (IsReduced (Localization.Away P.key))

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
