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

public import LeanK6.LinkInvariants.LinkGeometry.Short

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

open Ambient
variable {F : LinkApprox.Framing L} {G : LinkApprox.Framing M}

theorem Short.refl (L : C1Link C E3) : Short L L := by
  refine ⟨⟨fun _ => 0, ?_,0,fun _ _ => rfl⟩,fun _ _ => (sub_self _).symm⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_self]
  positivity

theorem Short.act {D : Shift E3} (b : ∀ c t, D.displacement (L.curve c t) =
    M.curve c t - L.curve c t) (u : unitInterval) (c : C) (t : ℝ) :
    D.act u (L.curve c t) = linearPath (L.curve c) (M.curve c) u t := by
  rw [Shift.act,b,linearPath,blend]
  module

theorem Short.embedded (h : Short L M) (u : unitInterval) :
    Embedded (fun c => linearPath (L.curve c) (M.curve c) u) := by
  obtain ⟨D,b⟩ := h
  intro i j s t e
  dsimp only at e
  rw [← Short.act b,← Short.act b] at e
  exact L.embedded _ _ _ _ ((D.lower_act u).injective e)

structure Slide (F : LinkApprox.Framing L) (G : LinkApprox.Framing M) : Prop where
  short : Short L M
  good : ∀ u c t, LinearIndependent ℝ ![linearPath (deriv (L.curve c)) (deriv (M.curve c)) u t,
    linearPath (F.vector c) (G.vector c) u t]

namespace Slide

variable (h : Slide F G)

include h in
theorem tangent (u : unitInterval) (c : C) (t : ℝ) :
    LinearIndependent ℝ ![deriv (linearPath (L.curve c) (M.curve c) u) t,
      linearPath (F.vector c) (G.vector c) u t] := by
  rw [deriv_linearPath (L.smooth c) (M.smooth c)]
  exact h.good u c t

def core (u : unitInterval) : C1Link C E3 where
  curve c := linearPath (L.curve c) (M.curve c) u
  periodic c := periodic_linearPath (L.periodic c) (M.periodic c) u
  smooth c := smooth_linearPath (L.smooth c) (M.smooth c) u
  immersed c t := (h.tangent u c t).ne_zero 0
  embedded := h.short.embedded u

def field (u : unitInterval) : LinkApprox.Framing (h.core u) where
  vector c := linearPath (F.vector c) (G.vector c) u
  periodic c := periodic_linearPath (F.periodic c) (G.periodic c) u
  smooth c := smooth_linearPath (F.smooth c) (G.smooth c) u
  transverse := h.tangent u

include h in
theorem regular (S : Stereo) (c : C) :
    Continuous (fun p : unitInterval × ℝ => smoothPair (liftFrame S (h.field p.1)) c p.2) := by
  simp only [lift_pair,liftPair,core,field,deriv_linearPath (L.smooth c) (M.smooth c)]
  have hp : Continuous S.pull :=
    ((S.smooth_back (m := 1+1)).fderiv_right (m := 1) le_rfl).continuous
  have x := continuous_linearPath (L.smooth c).continuous (M.smooth c).continuous
  have d := continuous_linearPath (L.smooth c).continuous_deriv_one (M.smooth c).continuous_deriv_one
  have v := continuous_linearPath (F.smooth c).continuous (G.smooth c).continuous
  exact ((S.smooth_back (m := 1)).continuous.comp x).prodMk
    (((hp.comp x).clm_apply d).prodMk ((hp.comp x).clm_apply v))

variable [Finite C]
include h in
theorem eq (S : Stereo) (col : C → D) :
    classOf (liftFrame S F) col = classOf (liftFrame S G) col := by
  obtain ⟨p,b⟩ := h.short
  apply motion_class (G:=liftFrame S G) _ col
  refine ⟨p.isotopy S,fun u => liftLink S (h.core u),fun u => liftFrame S (h.field u),
    ?_,?_,?_,?_,?_,h.regular S⟩
  · intro c t
    simp only [liftLink,core,comp_apply,linearPath_zero]
  · intro c t
    simp only [liftLink,core,comp_apply,linearPath_one]
  · intro c t
    simp only [liftFrame,field,core,linearPath_zero]
  · intro c t
    simp only [liftFrame,field,core,linearPath_one]
  intro u c t
  change ((p.isotopy S).flow u (S.toSphere (L.curve c t)) : E4) = _
  rw [p.isotopy_toSphere,Short.act b]
  rfl

end Slide

end LeanK6.Divisibility.Geometry
end

