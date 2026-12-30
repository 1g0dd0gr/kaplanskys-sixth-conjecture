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

public import LeanK6.LinkInvariants.HeightIntervals.Closed
public import LeanK6.LinkInvariants.Embeddings.Sections

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open LeanK6.Statements.Links LinkApprox Spatial Framing FramingMotion
variable {C : Type*} {n : ℕ} [NeZero n]
variable {B B' W W' U F : C → Fin n → E3}
    {i j k l : Vertex C n} {D : Type} {col : C → D}

theorem flat_height (hf : ∀ c, NoFlat (B c)) : Heights (cycle C n) (yCoord B) := by
  refine ⟨?_⟩
  rintro ⟨c,k⟩
  exact (hf c k).symm

theorem locate {i : V} (hy : Heights σ y) (r : Touches σ y h i) :
    ∃ k, ∃ t ∈ Ico (0 : ℝ) 1, (∀ z, coord σ z k t = edgeAt σ z y i h) ∧
      coord σ y k t = h ∧ ((t = 0 ∧ EndsAt σ k i) ∨ (0 < t ∧ k = i)) := by
  rcases r.cases with e|e|e
  · exact ⟨i,_,Ioo_subset_Ico_self e.fraction_mem,fun _ => coord_fraction ..,
      coord_height (hy.edge i) h,.inr ⟨e.fraction_mem.1,rfl⟩⟩
  · subst h
    refine ⟨i,0,left_mem_Ico.mpr one_pos,fun z => ?_,by simp [coord],.inl ⟨rfl,.inr rfl⟩⟩
    rw [end_edge (.inr rfl) hy]
    simp [coord]
  subst h
  refine ⟨σ i,0,left_mem_Ico.mpr one_pos,fun z => ?_,by simp [coord],.inl ⟨rfl,.inl rfl⟩⟩
  rw [end_edge (.inl rfl) hy]
  simp [coord]

theorem injective_coordinates (em : Embedded (fun c => polygonFin (B c)))
    (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1)
    (hx : coord (cycle C n) (xCoord B) i t = coord (cycle C n) (xCoord B) j u)
    (hy : coord (cycle C n) (yCoord B) i t = coord (cycle C n) (yCoord B) j u)
    (hz : coord (cycle C n) (zCoord B) i t = coord (cycle C n) (zCoord B) j u) :
    i = j ∧ t = u := by
  have eq : point B i t = point B j u := by
    ext r
    fin_cases r
    · exact (point_x B i t).trans (hx.trans (point_x B j u).symm)
    · exact (point_y B i t).trans (hy.trans (point_y B j u).symm)
    exact (point_z B i t).trans (hz.trans (point_z B j u).symm)
  obtain ⟨a,b,e⟩ := polygonFin_edge_injective em ht hu eq
  exact ⟨Prod.ext a b,e⟩

theorem centered (hn : 3 ≤ n) (hf : ∀ c, NoFlat (B c))
    (em : Embedded (fun c => polygonFin (B c))) :
    Centered (cycle C n) (xCoord B) (yCoord B) (zCoord B) := by
  have hy := flat_height hf
  refine ⟨hy,?_,cycle_noShort C hn⟩
  intro h i j hi hj ex ez ne
  obtain ⟨k,t,ht,ek,hk,mk⟩ := locate hy hi
  obtain ⟨l,u,hu,el,hl,ml⟩ := locate hy hj
  obtain ⟨rfl,rfl⟩ := injective_coordinates em ht hu ((ek _).trans (ex.trans (el _).symm))
    (hk.trans hl.symm) ((ek _).trans (ez.trans (el _).symm))
  rcases mk with ⟨rfl,a⟩|⟨p,rfl⟩ <;> rcases ml with ⟨w,b⟩|⟨w,b⟩
  · exact ⟨_,by simpa [coord] using hk,from_ends a b ne⟩
  · exact (lt_irrefl _ w).elim
  · exact (p.ne w.symm).elim
  exact (ne b).elim

end LeanK6.Divisibility.Slabs
end

