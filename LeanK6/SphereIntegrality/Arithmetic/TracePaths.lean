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

public import LeanK6.Rigidity.Cohomology.Extension.Edge
public import LeanK6.Rigidity.Cohomology.Atlas.PathCover

@[expose] public section

/-! # The degree-one comparison in the direction used by arithmetic rigidity

Represent a group cocycle as an affine action on the base fiber. Choose
one path from the basepoint to every other point and express all
transports in that fiber. A local primitive is a parallel section for
this affine action. It exists on a path-connected open precisely when
the local loops have a common fixed point.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Atlas Set Filter Topology
open scoped Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 140000

variable {X I K V : Type*} [TopologicalSpace X]
    [Field K] [AddCommGroup V] [Module K V]
    {o x y z : X}

def stem [PathConnectedSpace X] (o x : X) : Path o x :=
  if h : x = o then (Path.refl o).cast rfl h else PathConnectedSpace.somePath o x

theorem stem_refl [PathConnectedSpace X] (o : X) : stem o o = Path.refl o := by
  simp [stem]

variable (a : ∀ x : X, Path o x)

def loop (q : Path x y) : FundamentalGroup X o :=
  PathClasses.loop (((a x).trans q).trans (a y).symm)

theorem loop_join (u : Path x y) (v : Path y z) :
    loop a (u.trans v) = loop a v * loop a u :=
  PathClasses.window_join (a x) u (a y) v (a z)

theorem loop_hom {u v : Path x y} (h : u.Homotopic v) : loop a u = loop a v := by
  obtain ⟨h⟩ := h
  exact PathClasses.hom (((Path.Homotopy.refl (a x)).hcomp h).hcomp
    (Path.Homotopy.refl (a y).symm))

theorem loop_refl (x : X) : loop a (Path.refl x) = 1 :=
  PathClasses.window_eq (a x) _ (a x) ⟨Path.Homotopy.transRefl _⟩

theorem loop_symm (q : Path x y) : loop a q.symm = (loop a q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← loop_join]
  exact (loop_hom a ⟨(Path.Homotopy.reflTransSymm q).symm⟩).trans (loop_refl a _)

theorem loop_stem [PathConnectedSpace X] (q : Path o o) :
    loop (stem o) q = PathClasses.loop q := by
  unfold loop
  rw [stem_refl]
  exact PathClasses.hom (((Path.Homotopy.reflTrans q).hcomp (Path.Homotopy.refl _)).trans
    (Path.Homotopy.transRefl q))

variable (P : Period K (FundamentalGroup X o) V)

def Primitive (O : Set X) (s : X → V) : Prop :=
  ∀ {x y : X} (q : Path x y), (∀ t, q t ∈ O) → P.act (loop a q) (s x) = s y

theorem primitive_of_fixed {O : Set X} (connected : IsPathConnected O)
    (u : X) (hu : u ∈ O) (v : V)
    (fixed : ∀ q : Path u u, (∀ t, q t ∈ O) → P.act (loop a q) v = v) :
    ∃ s, Primitive a P O s := by
  choose q hq using fun w : O => connected.joinedIn u hu w.val w.property
  let s (w : X) := if h : w ∈ O then P.act (loop a (q ⟨w,h⟩)) v else 0
  refine ⟨s,?_⟩
  intro x y p hp
  have hx : x ∈ O := by simpa using hp 0
  have hy : y ∈ O := by simpa using hp 1
  let b : O := ⟨x,hx⟩
  let c : O := ⟨y,hy⟩
  have path : ∀ t, (((q b).trans p).trans (q c).symm) t ∈ O := by
    have e : Set.range (((q b).trans p).trans (q c).symm) ⊆ O := by
      rw [Path.trans_range,Path.trans_range,Path.symm_range]
      exact Set.union_subset (Set.union_subset (Set.range_subset_iff.mpr (hq b))
        (Set.range_subset_iff.mpr hp)) (Set.range_subset_iff.mpr (hq c))
    exact Set.range_subset_iff.mp e
  have h := fixed _ path
  rw [loop_join,loop_join,loop_symm] at h
  have e := congrArg (P.act (loop a (q c))) h
  rw [← P.act_mul,← mul_assoc,mul_inv_cancel,one_mul,P.act_mul] at e
  simpa only [s,dif_pos hx,dif_pos hy] using e

theorem principal_of_primitive [PathConnectedSpace X] (s : X → V)
    (h : Primitive (stem o) P Set.univ s) : P.Principal := by
  refine P.principal_iff.mpr ⟨s o,?_⟩
  intro g
  obtain ⟨q,rfl⟩ := PathClasses.onto g
  rw [← loop_stem]
  exact h q (fun _ => trivial)

variable (D : Charts X (V ≃ₗ[K] V) I)

theorem linear_transport (lin : P.T = Changes.algebra D o) (q : Path x y) (v : V) :
    P.T (loop a q) (D.T (a x) (D.T q v)) = D.T (a y) v := by
  rw [lin]
  change D.holonomy o (loop a q) _ = _
  rw [loop,Charts.holonomy_loop,D.read_trans,D.read_trans,D.read_symm,
    mul_inv_rev,inv_inv,mul_inv_rev]
  change D.T (a y) ((D.T q).symm ((D.T (a x)).symm (D.T (a x) (D.T q v)))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
