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

public import LeanK6.LinkInvariants.LinkGeometry.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

open StereoChange
variable [TopologicalSpace I] {N : I → SphereLink C} {H : ∀ i, SphereFraming (N i)}

theorem projected (h : Varies H) (p : ∀ i, (N i).Avoids S) :
    Vary (fun i => (N i).project S (p i)) ∧
      FieldVaries (N:=fun i => (N i).project S (p i)) (fun i => (H i).project S (p i)) := by
  have f (c : C) : Continuous (fun y : I × ℝ => (N y.1).curve c y.2) := (h c).fst
  have g (c : C) : Continuous (fun y : I × ℝ => S.push ((N y.1).curve c y.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (S.smooth_push (m:=1) ((N y.1).unit c y.2) (p y.1 c y.2)).continuousAt.tendsto.comp
      ((f c).tendsto y)
  refine ⟨⟨fun c => ?_,fun c => ?_⟩,fun c => (g c).clm_apply (h c).snd.snd⟩
  · apply continuous_iff_continuousAt.mpr
    intro y
    exact (S.hasFDerivAt_forward ((N y.1).unit c y.2) (p y.1 c y.2)).continuousAt.tendsto.comp
      ((f c).tendsto y)
  simp only [SphereLink.project_deriv]
  exact (g c).clm_apply (h c).snd.fst

variable [Finite C]

theorem locally_class (h : Varies H) (i : I) (col : C → D) :
    ∀ᶠ j in 𝓝 i, classOf (H i) col = classOf (H j) col := by
  obtain ⟨S,_,p⟩ := (N i).exists_positive_chart
  let U := {j | (N j).Avoids S}
  let y : U := ⟨i,p⟩
  let P (j : I) := classOf (H i) col = classOf (H j) col
  have u := h.pull (continuous_subtypeVal (p:=fun j => (N j).Avoids S))
  obtain ⟨v,w⟩ := projected u (S:=S) (fun j => j.property)
  have a : ∀ᶠ j : U in 𝓝 y, P j := by
    filter_upwards [v.slides w y] with j e
    exact (return_class (H i) p col).symm.trans ((e.eq S col).trans (return_class (H j) j.property col))
  have m := (eventually_nhds_subtype_iff U y P).mp a
  rwa [nhdsWithin_eq_nhds.mpr (show U ∈ 𝓝 (y:I) from h.avoids p)] at m

theorem isotopy_class [PreconnectedSpace I] (h : Varies H) (i j : I) (col : C → D) :
    classOf (H i) col = classOf (H j) col :=
  isPreconnected_univ.induction₂ (fun i j => classOf (H i) col = classOf (H j) col)
    (fun i _ => (locally_class h i col).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ u => u.symm) (mem_univ i) (mem_univ j)


end LeanK6.Divisibility.Geometry
end

