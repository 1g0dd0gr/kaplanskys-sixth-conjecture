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

public import LeanK6.Moduli.Stacks.EtaleCharts.JetFormTangent
public import LeanK6.Moduli.Stacks.Uniformization.Invariant

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000

namespace LeanK6.Divisibility.Algebraic
open CategoryTheory Orbifold Uniformization Filter Topology Metric
open scoped ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {P : Presentation} {E : LocalSystem P.atlas.Orb} {x y : P.Obj}

theorem Presentation.raw_transport {z t : P.Obj} (a : x ⟶ y) (e : x = z) (h : y = t) :
    P.raw (Groupoid.inv (eqToHom e) ≫ a ≫ eqToHom h) = P.raw a := by
  subst z t
  simp

namespace Presentation.LinearCharts

variable (L : P.LinearCharts)

theorem move_frame (a : x ⟶ y) :
    ∃ r : L.uniformize.Frame (x := P.atlas.vertex x) (y := P.atlas.vertex y) a,
      r.φ = move L.c (P.point x) (P.point y) (P.raw a) := by
  let D := L.uniformize
  let X := P.atlas.vertex x
  let Y := P.atlas.vertex y
  let b := Groupoid.inv (D.ref X) ≫ a ≫ D.ref Y
  have hb : P.raw b = P.raw a := P.raw_transport a (L.centre x).symm (L.centre y).symm
  obtain ⟨N,h,k,hN,e,g⟩ := L.near_arrow (L.zero (P.point x)) (L.zero (P.point y)) b
  let φ := move L.c (P.point x) (P.point y) (P.raw b)
  have d : ContDiffAt ℂ ∞ φ 0 := (k.inside 0 h).hol
  have edge : D.leg X (φ 0) ≫ P.atlas.jump (k.change.app 0 h) =
      P.atlas.jump a ≫ D.leg Y 0 := by
    suffices ∀ z : D.E, z = 0 → ∀ u : D.coord X z ⟶ D.coord Y 0, HEq u b →
        D.leg X z ≫ P.atlas.jump u = P.atlas.jump a ≫ D.leg Y 0 from this _ e _ g
    rintro _ rfl u hu
    have s : u = b := eq_of_heq hu
    rw [s,D.leg_zero,D.leg_zero,← P.atlas.jump_comp,← P.atlas.jump_comp]
    unfold b
    rw [← Category.assoc,Groupoid.comp_inv,Category.id_comp]
  refine ⟨⟨φ,N,hN.mem_nhds h,e,d,k.change,edge⟩,?_⟩
  change φ = _
  unfold φ
  rw [hb]

theorem invariant_move (η : L.uniformize.Section E) (a : x ⟶ y) (w : P.V) :
    η.val (P.atlas.vertex x)
      (fderiv ℂ (move L.c (P.point x) (P.point y) (P.raw a)) 0 w) =
      E.T (P.atlas.jump a) (η.val (P.atlas.vertex y) w) := by
  obtain ⟨r,hr⟩ := L.move_frame a
  rw [← hr]
  exact η.property (x := P.atlas.vertex x) (y := P.atlas.vertex y) a r w

end Presentation.LinearCharts

theorem ClosedHermitianForm.jet_form (k : ClosedHermitianForm P) (η : k.normal.Section E) {v w : P.V}
    (a : x ⟶ y) (r : P.R.Pt (DualNumber ℂ)) (hr : Affine.push Formal.π r = P.raw a)
    (hs : P.s.app r = (k.jetEquiv x v).val) (ht : P.t.app r = (k.jetEquiv y w).val) :
    η.val (P.atlas.vertex x) v = E.T (P.atlas.jump a) (η.val (P.atlas.vertex y) w) := by
  rw [← k.charts.jet_move a v w r hr hs ht]
  exact k.charts.invariant_move η a w

end LeanK6.Divisibility.Algebraic
end
