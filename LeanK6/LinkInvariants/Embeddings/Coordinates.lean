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
public import LeanK6.LinkInvariants.GeneralPosition.Determinacy
public import LeanK6.LinkInvariants.SmoothApproximation.Pole
public import LeanK6.LinkInvariants.SmoothApproximation.Sampling

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.Spatial

open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.LinkPosition

variable {C : Type*} {n : ℕ}

open Set

abbrev Vertex (C : Type*) (n : ℕ) := C × Fin n

def xCoord (v : C → Fin n → E3) (i : Vertex C n) : ℝ := v i.1 i.2 0
def yCoord (v : C → Fin n → E3) (i : Vertex C n) : ℝ := v i.1 i.2 1
def zCoord (v : C → Fin n → E3) (i : Vertex C n) : ℝ := v i.1 i.2 2

def xyRegular (v : C → Fin n → E3) : Prop := Regular (xCoord v) (yCoord v)

def setXY (v : C → Fin n → E3) (X Y : Vertex C n → ℝ) (c : C) (k : Fin n) : E3 :=
  WithLp.toLp 2 ![X (c,k),Y (c,k),v c k 2]

theorem setXY_regular (v : C → Fin n → E3) {X Y : Vertex C n → ℝ} (r : Regular X Y) :
    xyRegular (setXY v X Y) := r

theorem setXY_dist_lt {v : C → Fin n → E3} {X Y : Vertex C n → ℝ}
    {ε : ℝ} (hε : 0 < ε) (hx : ∀ i, |X i - xCoord v i| < ε / 2)
    (hy : ∀ i, |Y i - yCoord v i| < ε / 2) (c : C) (k : Fin n) :
    dist (setXY v X Y c k) (v c k) < ε := by
  have a := sq_lt_sq.mpr (show |X (c,k) - v c k 0| < |ε / 2| from by
    rw [abs_of_pos (half_pos hε)]; exact hx (c,k))
  have b := sq_lt_sq.mpr (show |Y (c,k) - v c k 1| < |ε / 2| from by
    rw [abs_of_pos (half_pos hε)]; exact hy (c,k))
  rw [EuclideanSpace.dist_eq,Real.sqrt_lt' hε]
  simp [setXY,Fin.sum_univ_succ,Real.dist_eq]
  nlinarith [sq_pos_of_pos hε]

theorem dense_xyRegular [Finite C] (n : ℕ) : Dense {v : C → Fin n → E3 | xyRegular v} := by
  let _ := Fintype.ofFinite C
  apply Metric.dense_iff.mpr
  intro v ε hε
  obtain ⟨X,Y,hx,hy,r⟩ := exists_regular (xCoord v) (yCoord v) (half_pos hε)
  refine ⟨setXY v X Y,?_,setXY_regular v r⟩
  rw [Metric.mem_ball,dist_pi_lt_iff hε]
  exact fun c => (dist_pi_lt_iff hε).mpr (setXY_dist_lt hε hx hy c)

theorem exists_regular_nearby [Finite C] (f : C → ℝ → E3) (n : ℕ) [NeZero n] :
    ∃ v : C → Fin n → E3, xyRegular v ∧ ∀ c, NearbyFin (f c) (v c) :=
  exists_nearbyFin f (dense_xyRegular n)

def cycle (C : Type*) (n : ℕ) [NeZero n] : Equiv.Perm (Vertex C n) :=
  (Equiv.refl C).prodCongr (Equiv.addRight (1 : Fin n))

variable [NeZero n]

@[simp] theorem cycle_apply (c : C) (k : Fin n) :
    cycle C n (c,k) = (c,k+1) := rfl

theorem cycle_noShort (C : Type*) (hn : 3 ≤ n) : NoShort (cycle C n) := by
  have one : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  constructor
  · rintro ⟨c,k⟩ e
    have a : k = k + 1 := congrArg Prod.snd e
    have b : (0 : Fin n) = 1 := add_left_cancel ((add_zero k).trans a)
    have q := congrArg Fin.val b
    rw [Fin.val_zero,one] at q
    omega
  · rintro ⟨c,k⟩ e
    have a : k = k + 1 + 1 := congrArg Prod.snd e
    rw [add_assoc] at a
    have b : (0 : Fin n) = 1 + 1 := add_left_cancel ((add_zero k).trans a)
    have q := congrArg Fin.val b
    rw [Fin.val_zero,Fin.val_add,one,Nat.mod_eq_of_lt (by omega)] at q
    omega

theorem blend_coord (v : C → Fin n → E3) (c : C) (k : Fin n) (u : ℝ) (d : Fin 3) :
    blend (v c k) (v c (k+1)) u d =
      coord (cycle C n) (fun i => v i.1 i.2 d) (c,k) u := by
  simp [blend,coord]

theorem interiors_disjoint {v : C → Fin n → E3}
    (a : Embedded (fun i => polygonFin (v i))) :
    InteriorsDisjoint (cycle C n) (xCoord v) (yCoord v) (zCoord v) := by
  rintro ⟨c,k⟩ ⟨d,l⟩ u hu t ht hx hy hz
  have eq : blend (v c k) (v c (k+1)) u = blend (v d l) (v d (l+1)) t := by
    ext i
    rw [blend_coord,blend_coord]
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨c',k',_⟩ := polygonFin_edge_injective a (Ioo_subset_Ico_self hu)
    (Ioo_subset_Ico_self ht) eq
  exact Prod.ext c' k'

end LeanK6.Divisibility.Spatial
end

