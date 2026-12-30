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

public import LeanK6.Moduli.Stacks.GeneralForms.Local

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {A B D : Orbifold.Atlas}

variable (E : LocalSystem B.Orb) (b : E.Z)
  (ξ : C(V,A.Obj)) {x : V}
  {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}

def restriction (F : A.Map B) (f : Change B (F.onPoints.comp ξ) η x) (v : V) :
    E.fiber (F.induced.obj (A.vertex (ξ x))) :=
  E.T (B.jump f.base) ((chart (A:=B) η).form E b (f.φ x) (f.tangent v))

variable {F G : A.Map B} (f : Change B (F.onPoints.comp ξ) η x)
  (g : Change B (G.onPoints.comp ξ) ζ x)
  (h : Normalized E b)
  (hf : (chart (A:=B) η).RegularAt E b (f.φ x))
  (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x))

include h hf in
theorem restriction_derivative {γ : C(ℝ,V)} {v : V} (hx : γ 0 = x) (hd : HasDerivAt γ v 0) :
    HasValue (fun t => ((chart (A:=A) ξ).map F.induced).potential E b x (γ t))
      (restriction E b ξ F f v) := by
  obtain ⟨r,u⟩ := pull_chart F ξ E b f h hf
  have w := ((chart (A:=A) ξ).map F.induced).curve E b x r hx hd
  rw [u] at w
  exact w

include h hf in
theorem restriction_unique (w : RealMap V (E.fiber (F.induced.obj (A.vertex (ξ x)))))
    (hw : ∀ v : V, HasValue
      (fun t : ℝ => ((chart (A:=A) ξ).map F.induced).potential E b x (x + t • v)) (w v)) (v : V) :
    w v = restriction E b ξ F f v := by
  obtain ⟨r,u⟩ := pull_chart F ξ E b f h hf
  exact ((hw v).unique (((chart (A:=A) ξ).map F.induced).line E b x v r)).trans (u v)

include h hf hg in
theorem restriction_flat (P : (E.pull F.induced).Flat (E.pull G.induced))
    (H : E.pullZ G.induced b = P.pushZ (E.pullZ F.induced b)) (v : V) :
    restriction E b ξ G g v = P.app (A.vertex (ξ x)) (restriction E b ξ F f v) := by
  obtain ⟨r,u⟩ := pull_chart F ξ E b f h hf
  exact ((pull_chart G ξ E b g h hg).2 v).symm.trans
    ((((chart (A:=A) ξ).flat_forms E b P H x r).2 v).trans (congrArg (P.app _) (u v)))

include h hf in
theorem independent (g : Change B (F.onPoints.comp ξ) ζ x)
    (hg : (chart (A:=B) ζ).RegularAt E b (g.φ x)) (v : V) :
    restriction E b ξ F f v = restriction E b ξ F g v :=
  ((pull_chart F ξ E b f h hf).2 v).symm.trans ((pull_chart F ξ E b g h hg).2 v)

section

variable {a : Representatives A.Orb} {k : Representatives B.Orb}
    (ss : E.Semisimple) (c : E.H)
local notation "ω" => k.lift E ss c

theorem restriction_equivariant (h : Normalized E ω)
    (hf : (chart (A:=B) η).RegularAt E ω (f.φ x)) (hg : (chart (A:=B) ζ).RegularAt E ω (g.φ x))
    (af : a.Admissible k F.induced) (ag : a.Admissible k G.induced)
    (P : (E.pull F.induced).Flat (E.pull G.induced))
    (hc : P.pushH (E.pullH F.induced c) = E.pullH G.induced c) (v : V) :
    restriction E ω ξ G g v = P.app (A.vertex (ξ x)) (restriction E ω ξ F f v) :=
  restriction_flat E _ ξ f g h hf hg P (Representatives.equivariant af ag E ss c P hc) v

theorem restriction_transport (α : F.induced ⟶ G.induced) (h : Normalized E ω)
    (hf : (chart (A:=B) η).RegularAt E ω (f.φ x)) (hg : (chart (A:=B) ζ).RegularAt E ω (g.φ x))
    (af : a.Admissible k F.induced) (ag : a.Admissible k G.induced) (v : V) :
    restriction E ω ξ G g v = E.parallel (α.app (A.vertex (ξ x))) (restriction E ω ξ F f v) :=
  restriction_equivariant E ξ f g ss c h hf hg af ag (E.forward α) (E.prism_class α c) v

theorem restriction_vanishes (h : Normalized E ω)
    (hf : (chart (A:=B) η).RegularAt E ω (f.φ x)) (af : a.Admissible k F.induced)
    (hc : E.pullH F.induced c = 0) (v : V) : restriction E ω ξ F f v = 0 :=
  ((pull_chart F ξ E _ f h hf).2 v).symm.trans
    (((chart (A:=A) ξ).restriction_zero E ss c af hc x).2 v)

variable (M : Atlas.Family A D B) {d d' : D.Obj}
  (f : Change B ((M.left d).onPoints.comp ξ) η x) (g : Change B ((M.left d').onPoints.comp ξ) ζ x)

theorem chart_lemma_4_1 (γ : D.vertex d ⟶ D.vertex d') (h : Normalized E ω)
    (hf : (chart (A:=B) η).RegularAt E ω (f.φ x)) (hg : (chart (A:=B) ζ).RegularAt E ω (g.φ x))
    (af : a.Admissible k (M.horizontal (D.vertex d)))
    (ag : a.Admissible k (M.horizontal (D.vertex d'))) (v : V) :
    restriction E ω ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ) (restriction E ω ξ (M.left d) f v) :=
  restriction_transport E ξ f g ss c (M.tracks γ) h hf hg af ag v

theorem chart_inertia (α : d ⟶ d) (h : Normalized E ω)
    (hf : (chart (A:=B) η).RegularAt E ω (f.φ x))
    (af : a.Admissible k (M.horizontal (D.vertex d))) (v : V) :
    E.parallel ((M.vertical (A.vertex (ξ x))).map (D.inertia d α))
      (restriction E ω ξ (M.left d) f v) = restriction E ω ξ (M.left d) f v :=
  (chart_lemma_4_1 E ξ ss c M f f (D.inertia d α) h hf hf af af v).symm

end


end LeanK6.Divisibility.GeneralForms
end
