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

public import LeanK6.Moduli.MarkedSpheres.Representatives

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

def Curves.clusters : Curves m → Finset (Cluster m) :=
  Quotient.lift Tree.vertices (fun _ _ (e : Tree.Iso _ _) => e.nodes)

@[simp] theorem clusters_at (G : Tree m) : G.classOf.clusters = G.vertices := rfl

instance compactCurves (m : ℕ) : CompactSpace (Curves m) :=
  ⟨by rw [← Set.range_eq_univ.mpr (forget_surjective (m:=m) 1)]
      exact isCompact_range quotient.continuous⟩

namespace Grafted

variable {t s n a : ℕ} (J : Join t s n a)

abbrev seam := innerSet J univ

@[simp] theorem mem_seam {i : Fin n} : i ∈ seam J ↔ i ∈ run n a s := by simp [seam]

variable {G : Tree n} {i k j : Fin n} {S : Cluster n}

theorem out_factor (v : seam J ∈ G.vertices) (f : G.Fork S i j)
    (e : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) (hk : k ∈ S) :
    outMap J (J.out k) ∈ S ∧ G.point S (outMap J (J.out k)) = G.point S k := by
  by_cases h : k ∈ run n a s
  · have lt : seam J ⊂ S := by
      have ns : ¬ S ⊆ seam J := fun sub => e ⟨(mem_seam J).mp (sub f.left),
        (mem_seam J).mp (sub f.right)⟩
      exact ⟨(G.nested v f.vertex ((mem_seam J).mpr h) hk).resolve_right ns,ns⟩
    have w := (mem_seam J).mpr ((outMap_mem J k).mpr h)
    exact ⟨lt.1 w,G.constant v f.vertex lt w ((mem_seam J).mpr h)⟩
  rw [outMap_eq J h]
  exact ⟨hk,rfl⟩

theorem out_image (v : seam J ∈ G.vertices) (f : G.Fork S i j)
    (e : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) (hk : k ∉ S) :
    outMap J (J.out k) ∉ S := by
  by_cases h : k ∈ run n a s
  · intro w
    rcases G.nested v f.vertex ((mem_seam J).mpr ((outMap_mem J k).mpr h)) w with sub|sub
    · exact hk (sub ((mem_seam J).mpr h))
    exact e ⟨(mem_seam J).mp (sub f.left),(mem_seam J).mp (sub f.right)⟩
  rwa [outMap_eq J h]

theorem substitute (v : seam J ∈ G.vertices)
    (e : ¬ (i ∈ run n a s ∧ j ∈ run n a s)) :
    G.coord i k j = G.coord (outMap J (J.out i)) (outMap J (J.out k)) (outMap J (J.out j)) := by
  by_cases d : i = j
  · simp [d]
  have f := G.fork d
  obtain ⟨hi,ei⟩ := out_factor J v f e f.left
  obtain ⟨hj,ej⟩ := out_factor J v f e f.right
  have g : G.Fork (G.join i j) (outMap J (J.out i)) (outMap J (J.out j)) :=
    ⟨f.vertex,hi,hj,by rw [ei,ej]; exact f.split⟩
  by_cases hk : k ∈ G.join i j
  · obtain ⟨hl,el⟩ := out_factor J v f e hk
    rw [f.finite hk,g.finite hl,normalize,normalize,ei,ej,el]
  rw [f.formula,g.formula,ite_eq_right hk,ite_eq_right (out_image J v f e hk)]

end Grafted

end LeanK6.Divisibility.Moduli
end
