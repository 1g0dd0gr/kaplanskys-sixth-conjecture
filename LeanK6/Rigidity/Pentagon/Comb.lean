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

public import LeanK6.Rigidity.Boundary.Interior

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 3600

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open BoundaryRigidity.RealLift
open scoped unitInterval

variable {m r : ℕ} [NeZero r]

theorem insert (n : ℕ) : Join 2 (n+2) (n+3) 0 := ⟨by omega,by decide,by omega⟩

def vertex (r : ℕ) [NeZero r] : ∀ m, Stable m r
  | 0 => (realRoots r ⟨fun _ => 0,fun i => i.elim0⟩).toStable
  | 1 => (realRoots r ⟨fun _ => 0,fun i j h => by omega⟩).toStable
  | 2 => pair r
  | n+3 => (insert n).graft (pair r) (vertex r (n+2))

theorem vertex_chamber : ∀ m, vertex r m ∈ chamber m r
  | 0 => (realRoots_positive _).chamber
  | 1 => (realRoots_positive _).chamber
  | 2 => pair_chamber
  | n+3 => (insert n).graft_chamber pair_chamber (vertex_chamber (n+2))

theorem vertex_coord : ∀ {m} (i j k : Fin m), i < j → j < k →
    (vertex r m).val i j k = ((0 : ℂ) : OnePoint ℂ)
  | 0, i, _, _, _, _ => i.elim0
  | 1, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _ => by omega
  | n+3, i, j, k, hi, hj => by
    have a : i ∈ run (n+3) 0 (n+2) := mem_run.mpr ⟨by omega,by omega⟩
    have b : j ∈ run (n+3) 0 (n+2) := mem_run.mpr ⟨by omega,by omega⟩
    by_cases c : k ∈ run (n+3) 0 (n+2)
    · rw [vertex,Join.graft_val,Join.ratio,ite_eq_left ⟨a,c⟩,ite_eq_left b]
      exact vertex_coord _ _ _ ((insert n).into_lt hi a b) ((insert n).into_lt hj b c)
    exact (insert n).graft_collapsed (pair r) (vertex r (n+2)) _ a _ b _ c

theorem coords_determine {y z : Stable m r} (hy : y ∈ chamber m r) (hz : z ∈ chamber m r)
    (same : ∀ i j k, i < j → j < k → y.val i j k = z.val i j k) : y = z := by
  have rest (a b c : Fin m) (ab : a < b) (bc : b < c) (i j k : Fin 3) :
      y.val (![a,b,c] i) (![a,b,c] j) (![a,b,c] k) =
      z.val (![a,b,c] i) (![a,b,c] j) (![a,b,c] k) := by
    have h : StrictMono (![a,b,c] : Fin 3 → Fin m) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro d
      fin_cases d
      · exact ab
      · exact bc
    exact congrFun (congrFun (congrFun (restrict_eq _ h hy hz (same a b c ab bc)) i) j) k
  apply Subtype.ext
  funext i j k
  rcases eq_or_ne i j with h|h
  · subst i; rw [stable_zero,stable_zero]
  rcases eq_or_ne i k with g|g
  · subst i; rw [stable_self,stable_self]
  rcases eq_or_ne j k with l|l
  · subst j; rw [right_value y _ _ g,right_value z _ _ g]
  rcases h.lt_or_gt with a|a
  · rcases l.lt_or_gt with b|b
    · exact same i j k a b
    rcases g.lt_or_gt with c|c
    · exact rest i k j c b 0 2 1
    exact rest k i j c a 1 2 0
  rcases g.lt_or_gt with b|b
  · exact rest j i k a b 1 0 2
  rcases l.lt_or_gt with c|c
  · exact rest j k i c b 2 0 1
  exact rest k j i c a 2 1 0

abbrev Triple (m : ℕ) := {p : Fin m × Fin m × Fin m // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def coords (m r : ℕ) [NeZero r] (x : ↥(chamber m r)) : Triple m → OnePoint ℂ :=
  fun p => x.val.val p.val.1 p.val.2.1 p.val.2.2

theorem coords_embedding (m r : ℕ) [NeZero r] : IsClosedEmbedding (coords m r) := by
  have : CompactSpace ↥(chamber m r) := isCompact_iff_compactSpace.mp chamber_closed.isCompact
  have cont : Continuous (coords m r) := by
    refine continuous_pi fun p => ?_
    exact (continuous_apply p.val.2.2).comp ((continuous_apply p.val.2.1).comp
      ((continuous_apply p.val.1).comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  apply cont.isClosedEmbedding
  intro y z h
  exact Subtype.ext (coords_determine y.property z.property fun i j k a b =>
    congrFun h ⟨(i,j,k),a,b⟩)

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
