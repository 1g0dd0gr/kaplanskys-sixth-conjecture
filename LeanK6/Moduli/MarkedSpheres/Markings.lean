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

public import LeanK6.Moduli.MarkedSpheres.Transitions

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

def platform (C : Tree m) (hm : 2 ≤ m) (k : Option (Fin m)) : C.Vertex :=
  k.elim (C.top hm) (C.leaf hm)

def anchorPair {C : Tree m} (U : C.Vertex) : Distance m :=
  ⟨_,_,(anchors U).ne⟩

def marking (C : Tree m) (hm : 2 ≤ m) (k : Option (Fin m)) :=
  anchorPair (C.platform hm k)

end Tree

namespace Distance
variable {A B D : Distance m} {k : Option (Fin m)} {q : Curves m}

def At (A : Distance m) (q : Curves m) (k : Option (Fin m)) : Prop :=
  match k with
  | none => A.locus q = univ
  | some i => i ∈ A.locus q ∧ ∀ B : Distance m, i ∈ B.locus q → A.Inside B q

theorem At.same (h : A.At q k) (g : B.At q k) : A.Same B q := by
  cases k with
  | none => exact Eq.trans h (Eq.symm g)
  | some i => exact Subset.antisymm (h.2 B g.1) (g.2 A h.1)

theorem at_mark {C : Tree m} (hm : 2 ≤ m) (h : q ∈ C.locus) (k : Option (Fin m))
    (f : C.Fork (C.platform hm k).val A.a A.b) : A.At q k := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  have sub : (C.platform hm k).val ⊆ A.locus (forget y) := f.join_eq ▸ h A.a A.b f.ne
  have d : C.Contraction (reconstruct y) := Tree.mem_locus.mp h
  cases k with
  | none => exact Subset.antisymm (subset_univ _) sub
  | some i =>
    refine ⟨sub (C.mem_leaf hm i),fun B hB => ?_⟩
    have e := C.leaf_le hm (V:=Tree.toVertex d ⟨_,(B.fork y).vertex⟩) hB
    exact (A.fork y).le (B.fork y).vertex (e f.left) (e f.right)

theorem marking_at {C : Tree m} (hm : 2 ≤ m) (h : q ∈ C.locus) (k : Option (Fin m)) :
    (C.marking hm k).At q k := at_mark hm h k (Tree.anchors _)

theorem at_exists (hm : 2 ≤ m) (q : Curves m) (k : Option (Fin m)) : ∃ A : Distance m, A.At q k := by
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  exact ⟨_,marking_at hm (reconstruct x).locus_self k⟩

theorem at_open (A : Distance m) (hm : 2 ≤ m) (k : Option (Fin m)) :
    IsOpen {q | A.At q k} := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  change A.At q k at hq
  obtain ⟨x,rfl⟩ := forget_surjective 1 q
  have e := hq.same (marking_at hm (reconstruct x).locus_self k)
  have z : A.locus (forget x) = ((reconstruct x).platform hm k).val :=
    Eq.trans e (class_locus (A:=(reconstruct x).marking hm k) _ (Tree.anchors _))
  have f := A.fork x
  rw [z] at f
  exact Filter.mem_of_superset ((reconstruct x).locus_open.mem_nhds (reconstruct x).locus_self)
    (fun _ h => at_mark hm h k f)

end Distance

end LeanK6.Divisibility.Moduli
end
