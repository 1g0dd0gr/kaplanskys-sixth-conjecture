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

public import LeanK6.Moduli.NormalizedBoundary.Presentation
public import LeanK6.Moduli.NormalizedBoundary.Fiber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 62000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

variable {W : Ambient m r S}

namespace Above

def pullObj (f : T ⟶ S) (X : Above W) : Above (W.restrict f) :=
  CostructuredArrow.mk (show (over m r T).obj (X.left.restrict f) ⟶ W.restrict f from
    X.hom.restrict f)

def pullMap (f : T ⟶ S) {X Y : Above W} (u : X ⟶ Y) : pullObj f X ⟶ pullObj f Y := by
  refine CostructuredArrow.homMk ((Object.pull m r f).map u.left) ?_
  have h : u.left.map ≫ Y.hom = X.hom := CostructuredArrow.w u
  exact (u.left.map.restrict_comp Y.hom f).symm.trans
    (congrArg (fun v => v.restrict f) h)

def pull (W : Ambient m r S) (f : T ⟶ S) : Above W ⥤ Above (W.restrict f) where
  obj X := pullObj f X
  map u := pullMap f u
  map_id _ := ext _ _
  map_comp _ _ := ext _ _

theorem point_pull (X : Above W) (f : T ⟶ S) :
    point ((pull W f).obj X) = (point X).pull f := rfl

end Above

namespace Presentation

def represented (P : Presentation W) (f : T ⟶ S) :
    Above (W.restrict f) ≌ Discrete (OverChart (P.chart.pull f)) :=
  (Above.discrete _).trans (Discrete.equivalence (P.points f).symm)

theorem represented_natural (P : Presentation W) (f : T ⟶ S)
    (X : Above (W.restrict f)) (g : U ⟶ T) :
    ((P.represented (g ≫ f)).functor.obj ((Above.pull (W.restrict f) g).obj X)).as =
      pullOver ((P.represented f).functor.obj X).as g := by
  change (P.points (g ≫ f)).symm (Above.point ((Above.pull (W.restrict f) g).obj X)) =
    pullOver ((P.points f).symm (Above.point X)) g
  apply (P.points (g ≫ f)).injective
  rw [Equiv.apply_symm_apply,natural,Equiv.apply_symm_apply,Above.point_pull]

end Presentation

theorem locally_representable (W : Ambient m r S) :
    ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), R f →
      ∃ x : Local m r T, (projection m r x.index).unop.hom.toRingHom.Finite ∧
        ∀ {U : Site} (g : U ⟶ T),
          Nonempty (Above (W.restrict (g ≫ f)) ≌ Discrete (OverChart (x.pull g))) := by
  obtain ⟨P,hP,k⟩ := presented_locally W
  refine ⟨P,hP,?_⟩
  intro T f h
  obtain ⟨p⟩ := k f h
  exact ⟨p.chart,p.finite,fun g => ⟨p.represented g⟩⟩

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
