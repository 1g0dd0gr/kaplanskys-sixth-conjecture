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

public import LeanK6.Moduli.MarkedSpheres.Sew

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C : Tree m} {V U : C.Vertex} {i j k : Fin m}

def locus (C : Tree m) : Set (Curves m) :=
  {q | ∀ i j, i ≠ j → C.join i j ⊆ support q.coords i j}

theorem mem_locus [NeZero r] {x : Stable m r} : forget x ∈ C.locus ↔ x ∈ C.vicinity := by
  change (∀ i j, i ≠ j → C.join i j ⊆ support (forget x).coords i j) ↔
    C.Contraction (reconstruct x)
  rw [contraction_iff,coords_forget,← reconstruct_coord x]
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun h =>
    by rw [((reconstruct x).fork h).domain]

theorem locus_open (C : Tree m) : IsOpen C.locus := by
  apply (quotient (m:=m) (r:=1)).isCoinducing.isOpen_preimage.mp
  rw [show forget ⁻¹' C.locus = C.vicinity (r:=1) from Set.ext fun _ => mem_locus]
  exact C.vicinity_open

theorem locus_self (C : Tree m) : C.classOf ∈ C.locus :=
  fun i j h => by
    change C.join i j ⊆ support C.coord i j
    rw [(C.fork h).domain]

theorem lifted_subset [NeZero r] {x : Stable m r} (h : x ∈ C.vicinity)
    (f : C.Fork V.val i j) : V.val ⊆ domain x i j :=
  fun _ e => mem_support.mpr
    (project_finite.mpr (mem_vicinity.mp h _ _ f.ne _ (by rw [f.join_eq]; exact e)))

theorem domain_same [NeZero r] {x : Stable m r} (h : x ∈ C.vicinity)
    {a b : Fin m} (f : C.Fork V.val i j) (g : C.Fork V.val a b) :
    domain x i j = domain x a b := by
  change C.Contraction (reconstruct x) at h
  have u := (reconstruct x).fork f.ne
  have v := (reconstruct x).fork g.ne
  unfold domain
  rw [← reconstruct_coord x,u.domain,v.domain]
  exact Subset.antisymm (u.le v.vertex (h.lift g f.left) (h.lift g f.right))
    (v.le u.vertex (h.lift f g.left) (h.lift f g.right))

def readPos (q : Curves m) (U : C.Vertex) (i : Fin m) : ℂ :=
  value (q.coords (first U) i (second U))

def recover (C : Tree m) (q : Curves m) : C.Data :=
  (fun s => readPos q s.1 s.2.val,fun V => readPos q (C.parent V) (second V.val) -
    readPos q (C.parent V) (first V.val))

theorem recover_smooth {p : C.Data} (h : p ∈ C.region) :
    C.recover (smooth h).classOf = p := by
  have e (U : C.Vertex) (i : Fin m) (hi : i ∈ U.val) :
      readPos (smooth h).classOf U i = expand p U i := smooth_read h hi
  apply Prod.ext
  · funext s
    exact (e _ _ s.2.property.1.1).trans (expand_slot p s)
  funext V
  exact (congrArg₂ (· - ·)
    (e _ _ ((C.parent_above V).1 (canonical_second V.val).1))
    (e _ _ ((C.parent_above V).1 (first_mem V.val)))).trans (expand_difference p V)

theorem readPos_forget [NeZero r] (x : Stable m r) (U : C.Vertex) :
    readPos (forget x) U = screen x (first U) (second U) := by
  funext i
  rw [readPos,coords_forget,screen]

end Tree

end LeanK6.Divisibility.Moduli
end
