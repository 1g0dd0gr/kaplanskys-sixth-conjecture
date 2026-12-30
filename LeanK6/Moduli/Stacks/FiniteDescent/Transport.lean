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

public import LeanK6.Moduli.Stacks.FiniteDescent.Local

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
variable {F G : A.Orb ⥤ B.Orb} (f : Charted F) (g : Charted G)
    (φ : Resolution P Q F) (ψ : Resolution P Q G) (α : F ⟶ G)

include D f g φ ψ

theorem equivariant (T : (E.pull F).Flat (E.pull G)) (e : T.pushH (E.pullH F c) = E.pullH G c) :
    E.pullZ G (H.canonical.lift E ss c) = T.pushZ (E.pullZ F (H.canonical.lift E ss c)) :=
  Representatives.equivariant (φ.admissible f D H) (ψ.admissible g D H) E ss c T e

theorem homotopy : E.pullZ G (H.canonical.lift E ss c) =
    (E.forward α).pushZ (E.pullZ F (H.canonical.lift E ss c)) :=
  D.equivariant H E ss c f g φ ψ (E.forward α) (E.prism_class α c)

theorem period_transport {x y : A.Orb} (p : x ⟶ y) :
    (H.canonical.lift E ss c).val _ _ (G.map p) =
      E.parallel (α.app x) ((H.canonical.lift E ss c).val _ _ (F.map p)) :=
  congrArg (fun b => b.val x y p) (D.homotopy H E ss c f g φ ψ α)

theorem chart_transport {ξ : C(V,A.Obj)} {x : V} (L : LocalChart P ξ x) (v : V) :
    ((chart (A:=A) ξ).map G).form E (H.canonical.lift E ss c) x v =
      E.parallel (α.app (A.vertex (ξ x)))
        (((chart (A:=A) ξ).map F).form E (H.canonical.lift E ss c) x v) := by
  have k := H.harmonic E ss c
  have t := φ.harmonic f D E _ k.1 (k.2 ())
  have h := L.regular (E:=E.pull F) (b:=E.pullZ F (H.canonical.lift E ss c))
    ⟨f.normalized k.1,fun _ => t⟩
  exact ((chart (A:=A) ξ).flat_forms E _ (E.forward α)
    (D.homotopy H E ss c f g φ ψ α) x h).2 v

include H ss in
theorem model_transport (p : Point P.model) (v : P.metric.K.E) :
    P.atModel (E.pull G) (E.pullH G c) p v =
      E.parallel (α.app (P.map.obj p)) (P.atModel (E.pull F) (E.pullH F c) p v) := by
  have k := H.harmonic E ss c
  have a := φ.harmonic f D E _ k.1 (k.2 ())
  have b := ψ.harmonic g D E _ k.1 (k.2 ())
  have h := (Probe.form _ _ _ b p v).symm.trans ((P.transport_value α E _ a b p v).trans
    (congrArg (E.parallel _) (Probe.form _ _ _ a p v)))
  rw [← H.canonical.represents E ss c]
  exact h

end

include D in
theorem vanishes {F : A.Orb ⥤ B.Orb} (f : Charted F) (φ : Resolution P Q F)
    (e : E.pullH F c = 0) : E.pullZ F (H.canonical.lift E ss c) = 0 :=
  Representatives.vanishes (φ.admissible f D H) E ss c e

end Covering

end LeanK6.Divisibility.FiniteDescent
end

