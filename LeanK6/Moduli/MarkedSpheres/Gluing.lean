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

public import LeanK6.Moduli.MarkedSpheres.Records

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {t s n a : ℕ} {J : Join t s n a} {C : Tree t} {D : Tree s} {G : Tree n}

structure Matches (h : Grafted J C D G) (ht : 2 ≤ t) (hs : 2 ≤ s)
    (A : C.Flags r) (B : D.Flags r) (E : G.Flags r) : Prop where
  outer : E.1 none = A.1 none
  seam : E.2 (h.inNode ht (D.top hs)) = A.1 (some ⟨a,J.mark⟩) * B.1 none
  oldMark : ∀ i, i ∉ run n a s → E.1 (some i) = A.1 (some (J.out i))
  newMark : ∀ i, i ∈ run n a s → E.1 (some i) = B.1 (some (J.into i))
  oldNode : ∀ U, E.2 (h.outNode U) = A.2 U
  newNode : ∀ V : D.Node, E.2 (h.inNode ht V.val) = B.2 V

theorem Restriction.matches {h : Grafted J C D G} {u : C.Weights r}
    {v : D.Weights r} {w : G.Weights r} (e : Restriction h u v w)
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Matches h ht hs (C.roots r ht u) (D.roots r hs v) (G.roots r hn w) := by
  constructor
  · rw [Tree.outer,Tree.outer,h.top_eq ht hn,e.outside]
  · rw [Tree.smoothing,h.seam_parent ht hs,Tree.marked,Tree.outer,e.outside]
    change w.1 (h.inside _) / _ = _
    rw [e.inside,div_eq_mul_inv,mul_inv_rev]
    ac_rfl
  · intro i hi
    rw [Tree.marked,Tree.marked,h.outside_leaf ht hn hi,e.old i hi,e.outside]
  · intro i hi
    rw [Tree.marked,Tree.marked,h.inside_leaf hs hn hi,e.new i hi,e.inside]
    congr 1
    rw [mul_mul_mul_comm,mul_inv_cancel,one_mul]
  · intro U
    rw [Tree.smoothing,Tree.smoothing,h.outside_parent,e.outside]
    exact congrArg (· / u.1 (C.parent U)) (e.outside U.val)
  intro V
  rw [Tree.smoothing,Tree.smoothing,h.inside_parent ht,e.inside]
  change w.1 (h.inside V.val) / _ = _
  rw [e.inside,mul_div_mul_left_eq_div]

theorem glue_roots {p : Labelled t r} {q : Labelled s r} (ht : 2 ≤ t) (hs : 2 ≤ s)
    (hn : 2 ≤ n) (h : Grafted J C D G)
    (ec : project p.proj = C.coord) (ed : project q.proj = D.coord)
    (eg : project (J.glue p q).proj = G.coord)
    (g : Automorphisms p) (k : Automorphisms q) :
    Matches h ht hs (Tree.flagInertia ht ec g) (Tree.flagInertia hs ed k)
      (Tree.flagInertia hn eg (glueAutomorphisms J p q (g,k))) := by
  have e := records_read eg (glueAutomorphisms J p q (g,k))
  exact (restriction h (records_read ec g) (records_read ed k) e).matches ht hs hn

def rootCharacters (hm : 2 ≤ m) (p : Labelled m r) :
    Automorphisms p ≃* (reconstruct p.proj).Flags r :=
  Tree.flagInertia hm (reconstruct_coord p.proj).symm

theorem labelled_glue_roots (J : Join t s n a) {p : Labelled t r} {q : Labelled s r}
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) (g : Automorphisms p) (k : Automorphisms q) :
    Matches (reconstruct_graft J p q) ht hs (rootCharacters ht p g) (rootCharacters hs q k)
      (rootCharacters hn (J.glue p q) (glueAutomorphisms J p q (g,k))) :=
  glue_roots ht hs hn (reconstruct_graft J p q) (reconstruct_coord p.proj).symm
    (reconstruct_coord q.proj).symm (reconstruct_coord _).symm g k

end LeanK6.Divisibility.Moduli
end
