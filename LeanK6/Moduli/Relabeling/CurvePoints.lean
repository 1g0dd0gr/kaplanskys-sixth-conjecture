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

public import LeanK6.Moduli.Relabeling.CurveCoarse
public import LeanK6.Moduli.Relabeling.LiftOutput
public import LeanK6.Moduli.RootStacks.Equations.TransportComplex
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRealize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint

def framedPoint (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Section (roots m r) O ⥤ Framed m r O :=
  (roots m r).evaluate ⋙ toFrame m r O

namespace Action
variable (F : Action m r)

def frameLink (X : Section (roots m r) O) :
    (F.app O).obj ((framedPoint m r).obj X) ⟶ (framedPoint m r).obj ((F.lift O).obj X) :=
  F.link X (𝟙 O) ((roots m r).supported _)

theorem frameLink_natural {X Y : Section (roots m r) O} (u : X ⟶ Y) :
    (F.app O).map ((framedPoint m r).map u) ≫ F.frameLink Y =
      F.frameLink X ≫ (framedPoint m r).map ((F.lift O).map u) := by
  have h := F.link_map X Y u (𝟙 O) ((roots m r).supported _) ((roots m r).supported _)
  unfold Square at h
  rw [Framed.res_refl] at h
  change (𝟙 _ ≫ (F.app O).map ((framedPoint m r).map u)) ≫ F.frameLink Y =
    F.frameLink X ≫ 𝟙 _ ≫ (framedPoint m r).map ((F.lift O).map u) at h
  rwa [Category.id_comp,Category.id_comp] at h

def frameIso : framedPoint m r ⋙ F.app O ≅ F.lift O ⋙ framedPoint m r :=
  NatIso.ofComponents (fun X => asIso (F.frameLink X)) (fun u => F.frameLink_natural u)

end Action

def frameCurve (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Framed m r O ⥤ RootCurve m r where
  obj x := x.value.curve
  map u := Frame.Transport.complex u
  map_id x := Frame.Transport.complex_id x.value
  map_comp f g := Frame.Transport.complex_join f g

variable (σ : Equiv.Perm (Fin m))

def curveComparison :
    (framedPoint m r ⋙ moveFunctor σ r O) ⋙ frameCurve m r ≅
    (relabel σ r).lift O ⋙ evaluateCurve m r :=
  CategoryTheory.Functor.isoWhiskerRight (relabel σ r).frameIso (frameCurve m r)

def curveIso (X : Section (roots m r) O) :
    (move σ ((framedPoint m r).obj X)).value.curve ≅
    curve (m:=m) (r:=r) (((relabel σ r).lift O).obj X) :=
  (curveComparison (r:=r) σ).app X

theorem curve_relabel (X : Section (roots m r) O) :
    (curve (m:=m) (r:=r) (((relabel σ r).lift O).obj X)).base =
      Curves.permute σ (curve (m:=m) (r:=r) X).base :=
  (curveIso σ X).hom.eq.trans (move_curve σ ((framedPoint m r).obj X))

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

