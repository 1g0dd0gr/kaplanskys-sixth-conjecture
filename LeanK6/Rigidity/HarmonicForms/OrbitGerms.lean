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

public import LeanK6.Rigidity.HarmonicForms.Chambers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


def ClearAt {W X : Type} [TopologicalSpace W] (c : W → X) (x : W) : Prop :=
  ∃ U ∈ 𝓝 x, InjOn c U

theorem ClearAt.germ {W X Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    {c : W → X} {x : Z} {f g : Z → W} (k : ClearAt c (f x))
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (e : g x = f x)
    (u : ∀ᶠ z in 𝓝 x, c (f z) = c (g z)) : f =ᶠ[𝓝 x] g := by
  obtain ⟨U,hU,i⟩ := k
  filter_upwards [u,hf.eventually hU,hg.eventually (e.symm ▸ hU : U ∈ 𝓝 (g x))]
    with z h a b using i a b h

theorem close_eq {W X : Type} [TopologicalSpace W] [TopologicalSpace X] [T2Space X]
    {x : W} {f g : W → X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∃ᶠ y in 𝓝 x, f y = g y) : f x = g x :=
  (isClosed_eq (continuous_fst (X:=X) (Y:=X)) continuous_snd).mem_of_frequently_of_tendsto
    h (hf.prodMk_nhds hg)

namespace Rotations
open MeasureTheory

variable {X W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : W → X} {r : ℝ}
    (R : Rotations ℝ c r)

theorem clear {d x : W} (hx : x ∈ ball (0 : W) r) (h : x ∈ R.good d) : ClearAt c x := by
  obtain ⟨a,k⟩ := mem_iUnion.mp h
  exact ⟨_,((R.chamber_open _ _).inter isOpen_ball).mem_nhds ⟨k,hx⟩,R.chamber_inj d a⟩

variable [FiniteDimensional ℝ W]

include R in
theorem regular_image {Z : Type} [TopologicalSpace Z] {f : Z → W} {y : Z}
    (hx : f y ∈ ball (0 : W) r) (hf : ContinuousAt f y)
    {β : W → Z} (t : Tendsto β (𝓝 (f y)) (𝓝 y))
    (u : ∀ᶠ z in 𝓝 (f y), c (f (β z)) = c z) : ∃ᶠ z in 𝓝 y, ClearAt c (f z) := by
  obtain ⟨d,hd⟩ := R.regularly (f y)
  have n := isOpen_ball.mem_nhds hx
  apply t.frequently
  apply ((hd.and_eventually n).and_eventually (u.and ((hf.tendsto.comp t).eventually n))).mono
  rintro z ⟨⟨a,b⟩,e,k⟩
  obtain ⟨g,hg⟩ := R.orbit z b _ k e.symm
  exact R.clear k (hg.symm ▸ R.good_move a g)

theorem regular_turn (g : R.G) {x : W} (hx : x ∈ ball (0 : W) r) :
    ∃ᶠ z in 𝓝 x, ClearAt c (R.turn g z) := by
  obtain ⟨d,hd⟩ := R.regularly x
  exact (hd.and_eventually (isOpen_ball.mem_nhds hx)).mono fun z h =>
    R.clear ((R.mem _).mpr h.2) (R.good_move h.1 g)

end Rotations


namespace Rotations

variable {X W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] {c : W → X} {r : ℝ}

def real (R : Rotations ℂ c r) : Rotations ℝ c r where
  G := R.G
  turn g := ⟨(R.turn g).toLinearEquiv.restrictScalars ℝ,(R.turn g).norm_map⟩
  unit := R.unit
  mul := R.mul
  faithful := fun _ _ e => R.faithful
    (LinearIsometryEquiv.ext fun x => DFunLike.congr_fun e x)
  fixed := R.fixed
  orbit := R.orbit

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

