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

public import LeanK6.Moduli.Relabeling.Partitions
public import LeanK6.Moduli.Relabeling.CurveEncoding
public import LeanK6.Moduli.Relabeling.Fiber
public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeLoops
public import LeanK6.Moduli.MarkedSpheres.PartitionLoops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Gerbe SiteCover RootSpace Orbifold Moduli.Grafted Moduli.Partitions
open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open LeanK6.PeriodMaps.Sphere.Geo LeanK6.PeriodMaps

variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
attribute [local instance] high low
local notation "O" => complexPoint
local notation "J" => boundaryJoin e d
local notation "F" => relabel (permutation e d) r
local notation "G" => partition_gerbe e d r
local notation "N" => normalization J (big_two e d) (small_two e d) r
local notation "A" => productAtlas J (big_two e d) (small_two e d) r
variable {x y : Sources e d r}

def encodedArrow (v : (G).atPair x ⟶ (G).atPair y) :
    (reindexMap e d r).base.obj (chartD J x) ⟶ (reindexMap e d r).base.obj (chartD J y) :=
  let a := (Charts.reading e d x).encode (Charts.reading e d y) v
  ⟨turns m r a.val,Subtype.ext (Room.projects a)⟩

theorem read_arrow (v : (G).atPair x ⟶ (G).atPair y) :
    encodedArrow e d (x:=x) (y:=y) v =
      (reindexMap e d r).base.map (ambientArrow J x y (Charts.original e d (x:=x) (y:=y) v)) :=
  Subtype.ext (Charts.encoded_gauge e d (x:=x) (y:=y) v)

theorem encoded_map (u : output J x ⟶ output J y) :
    encodedArrow e d (x:=x) (y:=y) (((F).lift O).map u) =
      (reindexMap e d r).base.map (ambientArrow J x y u) :=
  (read_arrow e d (x:=x) (y:=y) (((F).lift O).map u)).trans
    (congrArg (fun p : output J x ⟶ output J y =>
      (reindexMap e d r).base.map (ambientArrow J x y p)) (((F).lift O).preimage_map u))

theorem chart_square (v : (G).atPair x ⟶ (G).atPair y) :
    (reindexMap e d r).base.map ((N).base.map ((G).arrow x y v)) =
      encodedArrow e d (x:=x) (y:=y) v := by
  let u := Charts.original e d (x:=x) (y:=y) v
  have w : ((F).lift O).map u = v := Charts.map_original e d (x:=x) (y:=y) v
  refine Eq.trans ?_ (read_arrow e d (x:=x) (y:=y) v).symm
  have b := (G).arrow_reindex u
  rw [w] at b
  rw [b,Gerbe.normalization_square]

def path (u : (G).atPair x ⟶ (G).atPair y) : point e d x ⟶ point e d y :=
  ((Moduli.Partitions.cut e d).atlas r).jump (encodedArrow e d (x:=x) (y:=y) u)

theorem jump_square (u : output J x ⟶ output J y) :
    path e d (x:=x) (y:=y) (((F).lift O).map u) =
      (reindexMap e d r).induced.map (jump J u) := by
  rw [path,encoded_map,Gerbe.jump,(reindexMap e d r).map_jump]

theorem normalized_path (v : (G).atPair x ⟶ (G).atPair y) :
    path e d (x:=x) (y:=y) v =
      (reindexMap e d r).induced.map ((N).induced.map ((A).jump ((G).arrow x y v))) := by
  rw [path,(N).map_jump,(reindexMap e d r).map_jump,chart_square]

theorem step_square (u : input x ⟶ input y) :
    (pairMap e d r).map (step u) = path e d (x:=x) (y:=y) (((F).glue J O).map u) := by
  exact (congrArg (reindexMap e d r).induced.map (step_map J u)).trans
    (jump_square e d ((project J r O).map u)).symm

omit [Fact (2 ≤ m)] in
theorem input_loop (u : input x ⟶ input y) :
    atPair (big_two e d) (small_two e d) y.1 y.2 (charge u) = leg y x ≫ step u := by
  have w := charge_mem u
  generalize hu : charge u = g at w ⊢
  subst x
  have p : byMotion g y = u := charge_inj ((byMotion_charge g y).trans hu.symm)
  rw [loop_split,p]

theorem loop_square (u : input x ⟶ input y) :
    clutchMap e d y (charge u) = (pairMap e d r).map (leg y x) ≫
      path e d (x:=x) (y:=y) (((F).glue J O).map u) := by
  change (pairMap e d r).map (atPair (big_two e d) (small_two e d) y.1 y.2 (charge u)) = _
  rw [input_loop,CategoryTheory.Functor.map_comp,step_square]

theorem close_label (v : (G).atPair x ⟶ (G).atPair y)
    (a : point e d y ⟶ point e d y)
    (ha : a = (pairMap e d r).map (leg y x) ≫ path e d (x:=x) (y:=y) v) :
    loops e d Fact.out y a = ((G).arrow x y v).val := by
  rw [normalized_path] at ha
  let P0 := (gerbe J (big_two e d) (small_two e d) r).map (leg y x)
  let Q0 := (A).jump ((G).arrow x y v)
  have eq : a = reindexLoops e d y (P0 ≫ (N).induced.map Q0) :=
    ha.trans ((reindexMap e d r).induced.map_comp P0 ((N).induced.map Q0)).symm
  rw [eq]
  change nodeLoops J (big_two e d) (small_two e d) Fact.out y
    ((reindexLoops e d y).symm (reindexLoops e d y _)) = _
  rw [MulEquiv.symm_apply_apply]
  change nodePaths J (big_two e d) (small_two e d) Fact.out y y (P0 ≫ (N).induced.map Q0) = _
  rw [node_paths_comp J (big_two e d) (small_two e d) Fact.out y x y,
    show nodePaths J (big_two e d) (small_two e d) Fact.out y x P0 = 1 from leg_trivial J y x,one_mul,node_paths_apply]
  exact Orbifold.Action.label_jump (normalized J (big_two e d) (small_two e d) r) ((G).arrow x y v)

theorem loop_read (u : input x ⟶ input y) :
    loops e d Fact.out y (clutchMap e d y (charge u)) = (faceNode r e d).clutch (charge u) := by
  exact (close_label e d (x:=x) (y:=y) (((F).glue J O).map u) _ (loop_square e d u)).trans
    ((G).arrow_map u)

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
