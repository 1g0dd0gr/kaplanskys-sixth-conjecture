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

public import LeanK6.Moduli.Stacks.GeneralForms.Plot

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

variable {A B D : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} D]
variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Plot

variable (p : Plot A V)
    {E L : LocalSystem A} {a : Representatives A}
    (P : E.Flat L) (ss : E.Semisimple) (tt : L.Semisimple) (b : E.Z) (c : L.Z)

theorem flat_of_classes
    (hb : b = a.lift E ss (E.classOf b)) (hc : c = a.lift L tt (L.classOf c))
    (h : P.pushH (E.classOf b) = L.classOf c)
    (x : V) (hx : p.RegularAt E b x) :
    p.RegularAt L c x ∧ ∀ v, p.form L c x v = P.app (p.pt x) (p.form E b x v) := by
  have eq : c = P.pushZ b := hc.trans (by rw [← h,a.natural P ss tt,← hb])
  rw [eq]
  exact p.post E b P x hx

variable (E : LocalSystem B) {F G : A ⥤ B} (b : E.Z) (α : F ⟶ G)

theorem flat_forms (P : (E.pull F).Flat (E.pull G))
    (h : E.pullZ G b = P.pushZ (E.pullZ F b)) (x : V) (hx : (p.map F).RegularAt E b x) :
    (p.map G).RegularAt E b x ∧ ∀ v, (p.map G).form E b x v =
      P.app (p.pt x) ((p.map F).form E b x v) := by
  have w := p.post (E.pull F) (E.pullZ F b) P x hx
  rw [← h] at w
  exact w

theorem transport_of_canonical
    (ss : (E.pull F).Semisimple) (tt : (E.pull G).Semisimple)
    (hf : E.pullZ F b = a.lift (E.pull F) ss (E.pullH F (E.classOf b)))
    (hg : E.pullZ G b = a.lift (E.pull G) tt (E.pullH G (E.classOf b)))
    (x : V) (hx : (p.map F).RegularAt E b x) :
    (p.map G).RegularAt E b x ∧ ∀ v, (p.map G).form E b x v =
      E.parallel (α.app (p.pt x)) ((p.map F).form E b x v) :=
  p.flat_of_classes (E.forward α) ss tt _ _ hf hg (E.prism_class α (E.classOf b)) x hx

variable {k : Representatives B} (sem : E.Semisimple) (z : E.H)
    (hf : a.Admissible k F) (hg : a.Admissible k G)

include hf hg in
theorem transport (x : V) (hx : (p.map F).RegularAt E (k.lift E sem z) x) :
    (p.map G).RegularAt E (k.lift E sem z) x ∧ ∀ v,
      (p.map G).form E (k.lift E sem z) x v =
      E.parallel (α.app (p.pt x)) ((p.map F).form E (k.lift E sem z) x v) :=
  p.flat_forms E _ (E.forward α) (Representatives.homotopy hf hg E sem z α) x hx

include hf hg in
theorem equivariant (P : (E.pull F).Flat (E.pull G)) (hc : P.pushH (E.pullH F z) = E.pullH G z)
    (x : V) (hx : (p.map F).RegularAt E (k.lift E sem z) x) :
    (p.map G).RegularAt E (k.lift E sem z) x ∧ ∀ v,
      (p.map G).form E (k.lift E sem z) x v =
      P.app (p.pt x) ((p.map F).form E (k.lift E sem z) x v) :=
  p.flat_forms E _ P (Representatives.equivariant hf hg E sem z P hc) x hx

include hf in
theorem restriction_zero (hc : E.pullH F z = 0) (x : V) :
    (p.map F).RegularAt E (k.lift E sem z) x ∧
      ∀ v, (p.map F).form E (k.lift E sem z) x v = 0 := by
  have eq : (p.map F).potential E (k.lift E sem z) x = fun _ => 0 :=
    congrArg (fun w : (E.pull F).Z => fun y => w.val _ _ (p.edge x y))
      (Representatives.vanishes hf E sem z hc)
  unfold RegularAt form
  rw [eq]
  exact ⟨regular_zero x,derivative_const 0 x⟩

end Plot

open scoped CategoryTheory.Prod

theorem lemma_4_1 (f : A × D ⥤ B) (E : LocalSystem B) (ss : E.Semisimple) (z : E.H)
    {d d' : D} (γ : d ⟶ d') {a : Representatives A} {k : Representatives B}
    (hd : a.Admissible k (atPoint f d)) (hd' : a.Admissible k (atPoint f d'))
    (p : Plot A V) (x : V) (hx : (p.map (atPoint f d)).RegularAt E (k.lift E ss z) x) (v : V) :
    (p.map (atPoint f d')).form E (k.lift E ss z) x v =
      E.parallel (f.map (𝟙 (p.pt x) ×ₘ γ)) ((p.map (atPoint f d)).form E (k.lift E ss z) x v) :=
  (p.transport E (alongPath f γ) ss z hd hd' x hx).2 v

end LeanK6.Divisibility.GeneralForms
end
