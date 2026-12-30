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

public import LeanK6.Moduli.Relabeling.CurveNaturality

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

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigWitness : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallWitness : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

def toCurve (r : ℕ) [NeZero r] :
    (componentAtlas J r).Obj ⥤ RootCurve m r :=
  (reindexMap e d r).base ⋙ (Moduli.Cut.ambient D r).base ⋙ RootCurve.toRoots m r

def onPoints (r : ℕ) [NeZero r] : Section (roots m r) O ⥤ RootCurve m r :=
  (relabel (permutation e d) r).lift O ⋙ evaluateCurve m r

def atPair (x : Sources e d r) :
    (toCurve e d r).obj (Gerbe.chartD J x) ≅ (onPoints e d r).obj (Gerbe.output J x) :=
  (natural e d r).app (Gerbe.chartN J x)

variable {x y : Sources e d r}

theorem source_map (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    (source J r).map (Gerbe.classifyEquiv J x y u) = u :=
  (Gerbe.classifyEquiv J x y).symm_apply_apply u

theorem arrow_square (u : Gerbe.output J x ⟶ Gerbe.output J y) :
    (toCurve e d r).map (Gerbe.ambientArrow J x y u) ≫ (atPair e d y).hom =
      (atPair e d x).hom ≫ (onPoints e d r).map u := by
  let a := Gerbe.classifyEquiv J x y u
  have h := square e d a
  change (toCurve e d r).map ((normalization J Fact.out Fact.out r).base.map a) ≫
    (atPair e d y).hom = (atPair e d x).hom ≫ (onPoints e d r).map ((source J r).map a) at h
  rw [chart_image,show (source J r).map a = u from source_map e d u] at h
  exact h

theorem arrow_inertia (u : Gerbe.output J x ⟶ Gerbe.output J x)
    (b : (toCurve e d r).obj (Gerbe.chartD J x) ⟶ (onPoints e d r).obj (Gerbe.output J x)) :
    (toCurve e d r).map (Gerbe.ambientArrow J x x u) ≫ b =
      b ≫ (onPoints e d r).map u :=
  commutes_of_scale (conjugate_scale (arrow_square e d u)) b

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

