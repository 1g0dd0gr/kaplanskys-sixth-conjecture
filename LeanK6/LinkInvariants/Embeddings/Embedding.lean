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
public import LeanK6.LinkInvariants.Embeddings.Transport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set

variable [NeZero n] {v : C → Fin n → E3} {i j : Vertex C n} {t u : ℝ}

theorem split_parameter (v : C → Fin n → E3) (c : C) (s : ℝ) :
    ∃ k : Fin n, ∃ a ∈ Ico (0 : ℝ) 1,
      ((k.val : ℝ) + a) / n = Int.fract s ∧ polygonFin (v c) s = point v (c,k) a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  let x := (n : ℝ) * Int.fract s
  have hx : 0 ≤ x := mul_nonneg hn.le (Int.fract_nonneg _)
  have hxn : x < (n : ℝ) := mul_lt_of_lt_one_right hn (Int.fract_lt_one _)
  let k : Fin n := ⟨⌊x⌋₊,(Nat.floor_lt hx).mpr hxn⟩
  let a := x - k.val
  have ha : a ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hx),sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
  have eq : ((k.val : ℝ) + a) / n = Int.fract s := by
    rw [div_eq_iff hn.ne',mul_comm]
    exact add_sub_cancel _ _
  have same : polygonFin (v c) (Int.fract s) = polygonFin (v c) s := by
    simpa only [mul_one,Int.fract] using (periodic_polygonFin (v c)).sub_int_mul_eq (x := s) ⌊s⌋
  refine ⟨k,a,ha,eq,?_⟩
  rw [← same,← eq,polygonFin_edge _ k (Ico_subset_Icc_self ha)]
  rfl

theorem xyRegular.avoids_vertex (r : xyRegular v) (hn : 3 ≤ n) (ht : t ∈ Ioo (0 : ℝ) 1)
    (i j : Vertex C n) : point v i t ≠ v j.1 j.2 := by
  have R : Regular (xCoord v) (yCoord v) := r
  have s := cycle_noShort C hn
  have ne := R.inj.ne (s.step i)
  intro e
  have ex : coord (cycle C n) (xCoord v) i t = xCoord v j :=
    (point_x v i t).symm.trans (congrArg (fun d : E3 => d 0) e)
  have ey : coord (cycle C n) (yCoord v) i t = yCoord v j :=
    (point_y v i t).symm.trans (congrArg (fun d : E3 => d 1) e)
  apply R.no_vertex s ((active_iff_coord ne).mpr ⟨t,ht,ey⟩)
  rw [← ey,edgeAt_coord ne,ex]

theorem xyRegular.point_injective (r : xyRegular v) (hn : 3 ≤ n)
    (d : InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v))
    (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1)
    (e : point v i t = point v j u) : i = j ∧ t = u := by
  have R : Regular (xCoord v) (yCoord v) := r
  rcases ht.1.eq_or_lt with eq|lt <;> rcases hu.1.eq_or_lt with eq'|lt'
  · subst t
    subst u
    simp only [point,blend_zero] at e
    exact ⟨R.inj (congrArg (fun d : E3 => d 1) e),rfl⟩
  · subst t
    rw [point,blend_zero] at e
    exact (r.avoids_vertex hn ⟨lt',hu.2⟩ j i e.symm).elim
  · subst u
    have eq0 : point v j 0 = v j.1 j.2 := blend_zero _ _
    exact (r.avoids_vertex hn ⟨lt,ht.2⟩ i j (e.trans eq0)).elim
  · have ey : coord (cycle C n) (yCoord v) i t = coord (cycle C n) (yCoord v) j u := by
      rw [← point_y,← point_y,e]
    have ij : i = j := d i j _ ⟨lt,ht.2⟩ _ ⟨lt',hu.2⟩
      (by rw [← point_x,← point_x,e]) ey (by rw [← point_z,← point_z,e])
    subst j
    have ne := R.inj.ne ((cycle_noShort C hn).step i)
    exact ⟨rfl,(fraction_coord ne t).symm.trans
      ((congrArg (fraction (cycle C n) (yCoord v) i) ey).trans (fraction_coord ne u))⟩

theorem xyRegular.embedded (r : xyRegular v) (hn : 3 ≤ n)
    (d : InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v)) :
    Embedded (fun c => polygonFin (v c)) := by
  intro c c' s t e
  obtain ⟨i,a,ha,hs,es⟩ := split_parameter v c s
  obtain ⟨j,b,hb,ht,et⟩ := split_parameter v c' t
  have ab := r.point_injective hn d ha hb (es.symm.trans (e.trans et))
  obtain ⟨eq,rfl⟩ := ab
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  refine ⟨rfl,⌊s⌋ - ⌊t⌋,?_⟩
  rw [Int.cast_sub]
  linarith only [hs,ht,Int.fract_add_floor s,Int.fract_add_floor t]

theorem xyRegular.embedded_iff (r : xyRegular v) (hn : 3 ≤ n) :
    Embedded (fun c => polygonFin (v c)) ↔
      InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v) :=
  ⟨interiors_disjoint,r.embedded hn⟩

end LeanK6.Divisibility.Spatial
end

