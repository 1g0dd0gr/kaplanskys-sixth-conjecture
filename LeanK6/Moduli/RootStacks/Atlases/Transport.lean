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

public import LeanK6.Moduli.RootStacks.Transfer.Read
public import LeanK6.Moduli.RootStacks.Transfer.Binary
public import LeanK6.Moduli.RootStacks.IteratedMaps.Iterate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

variable {g : Twisted m r →* Twisted n r}
    (G : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) g)
    (E : LocalSystem (atlas n r).Orb) (ss : E.Semisimple) (c : E.H)

def applyFlat {L M : LocalSystem (atlas m r).Orb} (P : L.Flat M) (w : OneForm L) : OneForm M :=
  fun b =>
    letI := Module.restrictScalars ℝ ℂ (L.fiber (point b))
    letI := Module.restrictScalars ℝ ℂ (M.fiber (point b))
    letI := IsScalarTower.restrictScalars ℝ ℂ (L.fiber (point b))
    letI := IsScalarTower.restrictScalars ℝ ℂ (M.fiber (point b))
    ((P.app (point b)).restrictScalars ℝ).comp (w b)

def canonicalForms (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] : CanonicalForms (atlas m r).Orb where
  Form := OneForm
  representative L _ a := intrinsic L a
  push Q := applyFlat Q
  natural := by
    intro L M Q s t a
    funext x
    exact LinearMap.ext fun u => natural L s a t Q x u

include ss

theorem equivariant_pullback (P : (E.pull (onCurve F)).Flat (E.pull (onCurve G)))
    (e : P.pushH (E.pullH (onCurve F) c) = E.pullH (onCurve G) c)
    (b : RootCurve m r) (v : Directions m r) :
    pullback G E (intrinsic E c) b v =
      P.app (point b) ((pullback F E (intrinsic E c)) b v) := by
  have h := (canonicalForms m r).transport E c ((slice_admissible F).semisimple E ss)
    ((slice_admissible G).semisimple E ss) (pullback_eq F E ss c) (pullback_eq G E ss c) P e
  exact DFunLike.congr_fun (congrFun h b) v

theorem along (α : onCurve F ⟶ onCurve G) (b : RootCurve m r) (v : Directions m r) :
    pullback G E (intrinsic E c) b v =
      E.parallel (α.app (point b)) (pullback F E (intrinsic E c) b v) :=
  equivariant_pullback F G E ss c (E.forward α) (E.prism_class α c) b v

theorem along_derivative (α : F.base ⟶ G.base) (b : RootCurve m r) (v : Directions m r) :
    pullback G E (intrinsic E c) b v =
      E.parallel (toCurves.map (α.app (fromCurves.obj (point b))))
        (pullback F E (intrinsic E c) b v) := by
  obtain ⟨u,rfl,h⟩ := velocities b v
  exact (pullback_computes G E ss c u v h).unique
    ((pullback_computes F E ss c u v h).map
      (E.parallel ((conjugatePath fromCurves α toCurves).app (point (u 0)))).toLinearMap
      (fun s => curve_transport (liftData F) (liftData G) E ss c α
        ((atlas m r).segment ⟦Atlas.radial (A:=atlas m r) u s⟧)))

open scoped CategoryTheory.Prod
variable {D : Type} [Groupoid.{0} D]
    (U : Gluing D (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

def total := (fromCurves.prod (𝟭 D)) ⋙ U.total ⋙ toCurves

def restrictionFamily : (model m r).HolomorphicFamily D (model n r) where
  map := total U
  lift d := chartSlice (U.slice d)

theorem family_equation {d d' : D} (γ : d ⟶ d') :
    ((restrictionFamily U).lift d').pull E ss c =
      (model m r).coefficientMap (E.forward (alongPath (total U) γ))
        (((restrictionFamily U).lift d).pull E ss c) := by
  have t := RootTransfer.iterate (RootTransfer.left r) (RootTransfer.right r) U γ
    (E.pull toCurves) (to_admissible.semisimple E ss) (E.pullH toCurves c)
  funext i
  cases i
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  let p : Labelled m r := ((sphereAtlas m r).point x).val
  change ((chartSlice (U.slice d')).pull E ss c ()).val (spherePoint p) v =
    E.parallel (toCurves.map
      (U.total.map (fromCurves.map (𝟙 (point (fromStable p.proj))) ×ₘ γ)))
      (((chartSlice (U.slice d)).pull E ss c ()).val (spherePoint p) v)
  rw [fromCurves.map_id]
  exact RootTransfer.chart_equation (U.slice d) (U.slice d') E ss c
    (alongPath U.total γ) t p v

theorem lemma_4_1 {d d' : D} (γ : d ⟶ d') (b : RootCurve m r) (v : Directions m r) :
    pullback (U.slice d') E (intrinsic E c) b v =
      E.parallel ((total U).map (𝟙 (point b) ×ₘ γ)) (pullback (U.slice d) E (intrinsic E c) b v) := by
  have h := family_equation E ss c U γ
  obtain ⟨w,rfl⟩ := (identify (frame b)).surjective v
  refine (read_pullback (U.slice d') E ss c (frame b) w).trans (Eq.trans ?_
    (congrArg (E.parallel ((total U).map (𝟙 (point b) ×ₘ γ)))
      (read_pullback (U.slice d) E ss c (frame b) w).symm))
  have t := DFunLike.congr_fun
    (congrFun (congrArg Subtype.val (congrFun h ())) (spherePoint (frame b).label)) w
  exact (congrArg ((E.pull (onCurve (U.slice d'))).parallel (shift (frame b))) t).trans
    ((E.forward (alongPath (total U) γ)).natural (Groupoid.inv (shift (frame b))) _).symm

theorem inertia {d : D} (γ : d ⟶ d) (b : RootCurve m r) (v : Directions m r) :
    E.parallel ((total U).map (𝟙 (point b) ×ₘ γ))
      (pullback (U.slice d) E (intrinsic E c) b v) = pullback (U.slice d) E (intrinsic E c) b v :=
  (lemma_4_1 E ss c U γ b v).symm

end LeanK6.Divisibility.RootSpace
end
