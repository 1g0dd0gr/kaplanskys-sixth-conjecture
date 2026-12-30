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

public import LeanK6.Moduli.Stacks.ChartMaps.Analytic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.ChartMaps.LocalMap
open CategoryTheory Orbifold Uniformization

variable {A B R : Atlas} {D : Normal A} {K : Normal B} {F : LocalMap R B}
    {L : A.Map R} {x : A.Orb} [LocallyPathConnectedSpace R.Obj]

theorem centred_jump (F : LocalMap R B) (L : A.Map R) (K : Normal B)
    {a b : A.Obj} (h : a = b) (i : R.Obj) (hi : i = L.onPoints a) (s : L.onPoints b ∈ F.U i)
    (y : B.Orb) (hy : y = F.atPoint (L.onPoints a)) (z : K.E) (hz : z = 0)
    (e : F.obj i ⟨L.onPoints b,s⟩ = K.coord y z) :
    F.induced.map (L.induced.map (A.jump (eqToHom h))) ≫
      B.jump (F.arrow (F.mem _) s (𝟙 _) ≫ eqToHom e) ≫ inv (K.leg y z) = eqToHom hy.symm := by
  subst b i y z
  rw [eqToHom_refl,A.jump_id,L.induced.map_id,F.induced.map_id,Category.id_comp,
    F.unit,Category.id_comp,K.leg_zero]
  exact IsIso.hom_inv_id _


structure Germ.Anchored (g : Germ D K F L x) : Prop where
  index : g.i = L.onPoints (A.point x)
  target : g.y = F.atPoint (L.onPoints (A.point x))
  graph : ∀ z, ∀ hz : z ∈ g.V,
    ∃ e : F.obj g.i ⟨L.onPoints (D.coord x z),g.inside hz⟩ = K.coord g.y (g.φ z),
      g.arrow z hz = eqToHom e

theorem Germ.centred_initial (g : Germ D K F L x) (h : g.Anchored) :
    g.initial = eqToHom h.target.symm := by
  obtain ⟨e,u⟩ := h.graph 0 g.init
  rw [Germ.initial,D.leg_zero,Germ.toChart,u]
  exact centred_jump F L K (D.centre (A.point x)).symm g.i h.index _ _ h.target _ g.centred e

end LeanK6.Divisibility.ChartMaps.LocalMap
end
