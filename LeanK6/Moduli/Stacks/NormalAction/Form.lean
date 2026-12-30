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

public import LeanK6.Moduli.Stacks.NormalAction.Conjugate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Display
variable {X Y : Manifold} {A B : Orbifold.Atlas} (R : Display X A) (S : Display Y B)

variable (E : LocalSystem A.Orb) (s : E.Semisimple) (a : E.H)

theorem agrees (p : Point X.M) :
    X.normal.potential (E.pull R.toAtlas)
      (X.normal.canonical.lift _ (R.admissible.semisimple E s) (E.pullH R.toAtlas a))
      (X.test.map.obj p) =ᶠ[𝓝 (0:X.E)]
    fun z => (R.presents.canonical.lift E s a).val _ _ (R.forget.map
      (Point.edge p ⟨X.K.c p.lift z⟩ 1)) := by
  rw [R.equal]
  filter_upwards [X.agrees ⟨p.lift⟩] with z hz
  change (R.presents.canonical.lift E s a).val _ _
    (R.toAtlas.map (X.normal.leg (X.test.map.obj p) z)) = _
  rw [X.leg_eq]
  erw [Functor.comp_map,X.read]
  change (R.presents.canonical.lift E s a).val _ _
    (R.forget.map (Point.edge p ⟨(X.normal.c ⟨p.lift⟩ z).val⟩ 1)) = _
  rw [hz]
  rfl

theorem value (p : Point X.M) :
    X.normal.omega (E.pull R.toAtlas) (R.admissible.semisimple E s)
      (E.pullH R.toAtlas a) (X.test.map.obj p) =
    R.test.value E (R.presents.canonical.lift E s a) p :=
  derivative_congr (R.agrees E s a p)

end Display

end LeanK6.Divisibility.NormalAction
end

