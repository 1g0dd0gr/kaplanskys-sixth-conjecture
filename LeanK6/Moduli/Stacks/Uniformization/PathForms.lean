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

public import LeanK6.Moduli.Stacks.Uniformization.Global

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}


variable {ι J : Type} {P : ι → Test A.Orb} {Q : J → Test B.Orb}

namespace Decomposition
variable (D : Decomposition P)

variable (H : Decomposition Q) {F G : A.Orb ⥤ B.Orb}
    (f : Charted F) (g : Charted G) (u : Realizes P Q F) (w : Realizes P Q G)
    (α : F ⟶ G) (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H)

include D f g u w

theorem transport :
    E.pullZ G (H.canonical.lift E s a) =
      (E.forward α).pushZ (E.pullZ F (H.canonical.lift E s a)) :=
  Representatives.homotopy (D.admissible H f u) (D.admissible H g w) E s a α

theorem along {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ : C(V,A.Obj)} {z : V} {i : ι} (r : ChartLift A (P i) ξ z) (v : V) :
    ((chart (A:=A) ξ).map G).form E (H.canonical.lift E s a) z v =
      E.parallel (α.app (A.vertex (ξ z)))
        (((chart (A:=A) ξ).map F).form E (H.canonical.lift E s a) z v) := by
  have k := H.tested f u E s a
  have t := (r.form (E.pull F) _ k.1 (k.2 i)).1
  exact ((chart (A:=A) ξ).flat_forms E _ (E.forward α)
    (D.transport H f g u w α E s a) z t).2 v

end Decomposition

namespace Single

variable {T : Test A.Orb} {U : Test B.Orb}

theorem decompose (h : Presents T) : Decomposition (Presents.tests T) where
  full _ := h.full
  reach x := ⟨(),h.choose x,Groupoid.inv (h.compare x),vertical_inv (h.compare_vertical x)⟩
  disjoint _ := Subsingleton.elim _ _
  basic _ {_ _} p := (h.basic p).mp

theorem equal (h : Presents T) (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H) :
    h.canonical.lift E s a = (decompose h).canonical.lift E s a :=
  (h.recognize ((decompose h).harmonic E s a) s ((decompose h).canonical.represents E s a)).symm

theorem realizes {F : A.Orb ⥤ B.Orb} (u : T.StackLift U F) :
    Decomposition.Realizes (Presents.tests T) (Presents.tests U) F :=
  fun _ => ⟨(),⟨u⟩⟩

end Single


end LeanK6.Divisibility.Uniformization
end

