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

public import LeanK6.Moduli.Stacks.EtaleCharts.Curve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Topology Filter Formal

variable {X Y : Affine} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {q : V → X.C} {p : V → Y.C} {v : V} {w : X.Pt (DualNumber ℂ)}

theorem Regular.fst_app {T : Type} [CommRing T] [Algebra ℂ T] (a : (X.prod Y).Pt T) :
    (Regular.fst X Y).app a = Affine.left a :=
  Subtype.ext (funext fun i => MvPolynomial.aeval_X _ (Sum.inl i))

theorem Regular.snd_app {T : Type} [CommRing T] [Algebra ℂ T] (a : (X.prod Y).Pt T) :
    (Regular.snd X Y).app a = Affine.right a :=
  Subtype.ext (funext fun i => MvPolynomial.aeval_X _ (Sum.inr i))

namespace Affine.HasJet

theorem pair_unique {r : (X.prod Y).Pt (DualNumber ℂ)} {t : Y.Pt (DualNumber ℂ)}
    (h : HasJet (fun z => pair (q z) (p z)) v r)
    (hq : HasJet q v w) (hp : HasJet p v t) : r = pair w t := by
  have e := (h.regular (Regular.fst X Y)).congr (r := q)
    (Eventually.of_forall fun _ => Regular.fst_app _)
  have f := (h.regular (Regular.snd X Y)).congr (r := p)
    (Eventually.of_forall fun _ => Regular.snd_app _)
  rw [Regular.fst_app] at e
  rw [Regular.snd_app] at f
  rw [← e.unique hq,← f.unique hp,pair_proj]

theorem fixed (x : X.C) (v : V) :
    HasJet (fun _ => x) v (push (Algebra.ofId ℂ (DualNumber ℂ)) x) :=
  ⟨differentiableAt_const _,rfl,by rw [fderiv_const_apply]; rfl⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem comp {g : W → V} (h : DifferentiableAt ℂ g 0) (hz : g 0 = 0) {u : W}
    (j : HasJet q (fderiv ℂ g 0 u) w) : HasJet (q ∘ g) u w := by
  have d : DifferentiableAt ℂ (fun z => (q z).val) (g 0) := hz.symm ▸ j.diff
  refine ⟨d.comp _ h,by rw [Function.comp_apply,hz,j.start],?_⟩
  have k := fderiv_comp (𝕜 := ℂ) (f := g) 0 d h
  rw [hz] at k
  exact j.velocity.trans (DFunLike.congr_fun k.symm u)

end Affine.HasJet

theorem ClosedHermitianForm.coord_jet {P : Presentation} (k : ClosedHermitianForm P) (x : P.Obj) (v : P.V) :
    Affine.HasJet (fun z => P.point (k.normal.c x z)) v (k.jetEquiv x v).val :=
  ⟨(k.analytic.forward x).differentiableAt (by simp),
    (k.jetEquiv x v).property.trans (congrArg P.point (k.normal.centre x).symm),
    k.velocity_jetEquiv x v⟩

end LeanK6.Divisibility.Algebraic
end
