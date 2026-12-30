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

public import LeanK6.Moduli.RootStacks.Equations.ClusterTree
public import LeanK6.Moduli.RootStacks.Equations.Finite

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {K : Type} [Field K]

open IsLocalRing Finset

namespace Special
variable (q : Coarse T K) (O : ValuationSubring K) {i j k a b : Fin m}


def Adapted (U : Tree m) : Prop := ∀ i j, i ≠ j → U.join i j = domain q O i j

variable [Algebra ℂ K]

theorem exists_adapted : ∃ i : TreeIndex m, Adapted q O (tree i) := by
  refine ⟨index (reconstruct q O),?_⟩
  intro i j ne
  rw [tree_join]
  exact (fork_domain q O ne).join_eq

namespace Adapted

variable {q O} {U : Tree m}

omit [Algebra ℂ K] in
theorem of_fork (o : Adapted q O U) {A : Cluster m} (f : U.Fork A i j) :
    domain q O i j = A := by
  rw [← o i j f.ne,f.join_eq]

omit [Algebra ℂ K] in
theorem meets (o : Adapted q O U) : q.Meets U := by
  refine overlap_iff.mpr fun i j h k t => ?_
  rw [o i j h] at t
  exact (reads_lift q O t).unit

theorem integral (o : Adapted q O U) {A : Cluster m} (f : U.Fork A i j) (hk : k ∈ A)
    {x : Coarse U K} (h : q.Common x) {z : K} (t : x.Reads i k j z) :
    ∃ u : O, algebraMap O K u = z := by
  have r := reads_lift q O (i:=i) (j:=j) (k:=k) (by rw [o.of_fork f]; exact hk)
  exact ⟨_,r.unique (t.of_common h.symm)⟩

theorem admissible (o : Adapted q O U) {x : Coarse U K} (h : q.Common x)
    (s : U.Free → O) (b : U.Node → O)
    (hs : algebraMap O K ∘ s = x.shape) (hb : algebraMap O K ∘ b = x.normal) :
    IsUnit (denominator s b) := by
  refine (unit_discriminant _ _).mpr fun A i j f => ?_
  have e (k : Fin m) (hk : k ∈ A.val) :
      screen q O (first A) (second A) k = residue O (spread s (lengths s b) A k) := by
    refine (read_at q O ?_).2
    rw [spread_map,lengths_map,hs,hb]
    exact (Coarse.Reads.pos x A hk).of_common h.symm
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_sub,← e i f.left,← e j f.right]
  exact sub_ne_zero.mpr (separate q O (anchors A).ne f.ne
    ((o.of_fork f).trans (o.of_fork (anchors A)).symm))

theorem extend (o : Adapted q O U) : ∃ p : Coarse U O, q.Common (p.push (algebraMap O K)) := by
  let x := q.move U o.meets
  have h : q.Common x := ⟨o.meets,rfl⟩
  choose s hs using fun i : U.Free =>
    o.integral (anchors i.1) i.2.property.1.1 h (Coarse.Reads.slot x i)
  choose b hb using fun V : U.Node =>
    o.integral (axis V).above ((U.parent_above V).1 (axis V).below.right)
      h (Coarse.Reads.axis_normal x V)
  exact ⟨⟨s,b,o.admissible h s b (funext hs) (funext hb)⟩,o.meets,
    Coarse.ext (funext hs) (funext hb)⟩

end Adapted

end Special

end LeanK6.Divisibility.RootAlgebra
end
