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

public import LeanK6.Moduli.MarkedSpheres.Scales

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree.Axis
variable {C D : Tree m} {V : C.Node} {W : D.Node} {A : Axis V} {B : Axis W}
variable {q : Curves m} [NeZero r] {x : Stable m r}

theorem low_agree (A : Axis V) (B : Axis W) (e : V.val.val = W.val.val)
    (h : q ∈ C.locus) (g : q ∈ D.locus) : A.low.Same B.low q := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  have l : V.val.val ⊆ A.low.locus (forget y) := A.below.join_eq ▸ h A.i A.j A.below.ne
  have m : W.val.val ⊆ B.low.locus (forget y) := B.below.join_eq ▸ g B.i B.j B.below.ne
  exact Subset.antisymm
    ((A.low.fork y).le (B.low.fork y).vertex (m (e ▸ A.below.left)) (m (e ▸ A.below.right)))
    ((B.low.fork y).le (A.low.fork y).vertex (l (e.symm ▸ B.below.left)) (l (e.symm ▸ B.below.right)))

theorem outside (A : Axis V) : A.k ∉ V.val.val :=
  fun hk => A.above.split (C.constant V.val.property (C.parent V).property
    (C.parent_above V) A.below.left hk)

theorem toward_parent (h : q ∈ C.locus) (T : Cluster m)
    (v : T ∈ (reconstruct (r:=r) x).vertices) (eq : forget x = q) (s : V.val.val ⊂ T) :
    (C.parent V).val ⊆ T := by
  subst q
  exact C.parent_le V (T:=⟨_,(mem_locus.mp h : C.Contraction (reconstruct x)) v⟩) s

theorem high_contains (A : Axis V) (h : q ∈ C.locus) : V.val.val ⊂ A.high.locus q := by
  have le : (C.parent V).val ⊆ A.high.locus q := A.above.join_eq ▸ h A.i A.k A.above.ne
  exact ⟨Subset.trans (C.parent_above V).1 le,fun l => A.outside (l (le A.above.right))⟩

theorem high_le (A : Axis V) (B : Axis W) (e : V.val.val = W.val.val)
    (h : q ∈ C.locus) (g : q ∈ D.locus) : A.high.Inside B.high q := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  have s : V.val.val ⊂ B.high.locus (forget y) := by rw [e];exact B.high_contains g
  have t := toward_parent (V:=V) h _ (B.high.fork y).vertex rfl s
  exact (A.high.fork y).le (B.high.fork y).vertex (t A.above.left) (t A.above.right)

theorem high_agree (A : Axis V) (B : Axis W) (e : V.val.val = W.val.val)
    (h : q ∈ C.locus) (g : q ∈ D.locus) : A.high.Same B.high q :=
  Subset.antisymm (A.high_le B e h g) (B.high_le A e.symm g h)

end Tree.Axis

end LeanK6.Divisibility.Moduli
end
