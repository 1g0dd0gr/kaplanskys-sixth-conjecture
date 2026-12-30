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

public import LeanK6.Moduli.Stacks.FiniteDescent.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Covering

variable (D : Covering P) (H : Covering Q) (E : LocalSystem B.Orb)
    (ss : E.Semisimple) (c : E.H)

section

variable (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    {F G : A.Map B}
    (f : Change B (F.onPoints.comp ξ) η x) (g : Change B (G.onPoints.comp ξ) ζ x)
    (u : Resolution P Q F.induced) (w : Resolution P Q G.induced)
    (hf : LocalChart Q η (f.φ x)) (hg : LocalChart Q ζ (g.φ x))

include D u hf

include w hg in
theorem restriction_equivariant (T : (E.pull F.induced).Flat (E.pull G.induced))
    (e : T.pushH (E.pullH F.induced c) = E.pullH G.induced c) (v : V) :
    restriction E (H.canonical.lift E ss c) ξ G g v =
      T.app (A.vertex (ξ x)) (restriction E (H.canonical.lift E ss c) ξ F f v) := by
  have k := H.harmonic E ss c
  obtain ⟨a,ha⟩ := pull_chart F ξ E _ f k.1 (hf.canonical H E ss c)
  obtain ⟨_,hb⟩ := pull_chart G ξ E _ g k.1 (hg.canonical H E ss c)
  have eq := D.equivariant H E ss c (induced_charted F) (induced_charted G) u w T e
  exact (hb v).symm.trans ((((chart (A:=A) ξ).flat_forms E _ T eq x a).2 v).trans
    (congrArg (T.app _) (ha v)))

theorem restriction_vanishes (e : E.pullH F.induced c = 0) (v : V) :
    restriction E (H.canonical.lift E ss c) ξ F f v = 0 := by
  let T : (E.pull F.induced).Flat (E.pull F.induced) := ⟨fun _ => 0,fun _ _ => (map_zero _).symm⟩
  exact D.restriction_equivariant H E ss c ξ f f u u hf hf T (by rw [e,map_zero]) v

end

section
variable (M : Atlas.Family A C B) {d d' : C.Obj} (γ : C.vertex d ⟶ C.vertex d')
    (u : Resolution P Q (M.left d).induced) (w : Resolution P Q (M.left d').induced)
    (ξ : C(V,A.Obj)) {x : V} {η : C(W,B.Obj)} {ζ : C(U,B.Obj)}
    (f : Change B ((M.left d).onPoints.comp ξ) η x)
    (g : Change B ((M.left d').onPoints.comp ξ) ζ x)
    (hf : LocalChart Q η (f.φ x)) (hg : LocalChart Q ζ (g.φ x))

include D u w

theorem periods {a b : A.Orb} (p : a ⟶ b) :
    (H.canonical.lift E ss c).val _ _ ((M.left d').induced.map p) =
      E.parallel ((M.vertical a).map γ)
        ((H.canonical.lift E ss c).val _ _ ((M.left d).induced.map p)) :=
  D.period_transport H E ss c (induced_charted _) (induced_charted _) u w (M.tracks γ) p

include hf hg in
theorem lemma_4_1 (v : V) :
    restriction E (H.canonical.lift E ss c) ξ (M.left d') g v =
      E.parallel ((M.vertical (A.vertex (ξ x))).map γ)
        (restriction E (H.canonical.lift E ss c) ξ (M.left d) f v) :=
  D.restriction_equivariant H E ss c ξ f g u w hf hg
    (E.forward (M.tracks γ)) (E.prism_class (M.tracks γ) c) v

end

end Covering

end LeanK6.Divisibility.FiniteDescent
end

