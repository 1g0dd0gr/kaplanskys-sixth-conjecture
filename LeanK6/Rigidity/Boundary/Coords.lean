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
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open Topology Filter Pentagon
open scoped unitInterval

/-- At a fixed collision ratio the corresponding coordinate is
nondecreasing as a function of the distance from the diagonal edge. -/
theorem position_le {x y z t : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ 2-x) (ht : 0 < t)
    (h : z ≤ t) (e : x * (y+t*(2-y)) = y * (x+z*(2-x))) : x ≤ y := by
  by_contra! hxy
  have s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hy) hx
  linarith [mul_pos ht (sub_pos.mpr hxy)]

theorem off_diagonal (p q : Point) (ha : a p = a q) (hb : b p = b q)
    (h : Z p ≤ Z q) (hq : 0 < Z q) : p = q := by
  have x : X p ≤ X q := position_le (nonneg q).1 (nonneg p).2.2.2.1 hq h
    ((div_eq_div_iff (L_pos p).ne' (L_pos q).ne').mp ha)
  have y : Y p ≤ Y q := position_le (nonneg q).2.1 (nonneg p).2.2.2.2 hq h
    ((div_eq_div_iff (R_pos p).ne' (R_pos q).ne').mp hb)
  unfold Z at h
  exact Subtype.ext (Prod.ext (show X p = X q by linarith) (show Y p = Y q by linarith))

theorem diagonal_le (p q : Point) (hp : Z p = 0) (hq : Z q = 0)
    (hu : u p = u q) : X p ≤ X q := by
  by_contra! hx
  have h := (div_eq_div_iff (D_pos p).ne' (D_pos q).ne').mp hu
  rw [D,D,B,B,hp,hq] at h
  have e : A p * C q = A q * C p := by linarith
  obtain ⟨xp,yp,_,lp,rp⟩ := nonneg p
  obtain ⟨xq,yq,_,lq,rq⟩ := nonneg q
  unfold Z at hp hq
  unfold l at lp lq
  unfold Pentagon.r at rp rq
  have l : l p < l q := sub_lt_sub_left hx _
  have y : Y p < Y q := by linarith
  have t : Pentagon.r q < Pentagon.r p := sub_lt_sub_left y _
  have i : A q < A p := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx.le t rq (lt_of_le_of_lt xq hx)
  have j : C p < C q := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos y.le l lp (lt_of_le_of_lt yp y)
  have k : 0 < C q := lt_of_le_of_lt (mul_nonneg yp lp) j
  exact (mul_lt_mul_of_pos_right i k).not_ge (e.trans_le
    (mul_le_mul_of_nonneg_left j.le (mul_nonneg xq rq)))

/-- The ordinary coordinates and the two exceptional ratios separate
points on the closed pentagon. -/
theorem chart_inj (p q : Point) (hu : u p = u q) (ha : a p = a q) (hb : b p = b q) :
    p = q := by
  rcases (nonneg p).2.2.1.eq_or_lt with hp|hp
  · rcases (nonneg q).2.2.1.eq_or_lt with hq|hq
    · have x := le_antisymm (diagonal_le p q hp.symm hq.symm hu)
        (diagonal_le q p hq.symm hp.symm hu.symm)
      unfold Z at hp hq
      exact Subtype.ext (Prod.ext x (show Y p = Y q by linarith))
    · exact off_diagonal p q ha hb (hp ▸ hq.le) hq
  · rcases le_total (Z q) (Z p) with h|h
    · exact (off_diagonal q p ha.symm hb.symm h hp).symm
    · exact off_diagonal p q ha hb h (hp.trans_le h)

variable {r : ℕ} [NeZero r]

theorem data_inj : Function.Injective (data r) := by
  intro p q h
  obtain ⟨hp,hp',vp,ap,bp⟩ := box p
  obtain ⟨hq,hq',vq,aq,bq⟩ := box q
  have hu := coord_inj (sub_nonneg.mpr (hp'.trans vp)) (sub_nonneg.mpr (hq'.trans vq))
    (congrArg Prod.fst h)
  have hv := coord_inj (sub_nonneg.mpr vp) (sub_nonneg.mpr vq)
    (congrArg (fun d : Quad => d.2.1) h)
  have hb := coord_inj bp.1 bq.1 (congrArg (fun d : Quad => d.2.2.1) h)
  have he := coord_inj (mul_nonneg ap.1 bp.1) (mul_nonneg aq.1 bq.1)
    (congrArg (fun d : Quad => d.2.2.2) h)
  have x : u p = u q := sub_right_injective hu
  have y : v p = v q := sub_right_injective hv
  apply chart_inj p q x _ hb
  by_cases bz : b p = 0
  · have vn : v p ≠ 0 := by
      have g := (incidence p).2
      rw [bz,zero_mul] at g
      linarith
    apply mul_right_cancel₀ vn
    rw [← (incidence p).1,y,← (incidence q).1,x]
  · rw [← hb] at he
    exact mul_right_cancel₀ bz he

/-- The coordinate of a point with collision ratio c and diagonal
distance z. -/
def position (c z : ℝ) : ℝ := 2*c*z/(1-c+c*z)

theorem position_spec {c z : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) (hz : 0 ≤ z) :
    0 ≤ position c z ∧ position c z ≤ 2 ∧
      position c z = c * (position c z + z*(2-position c z)) := by
  have hd : 0 < 1-c+c*z := add_pos_of_pos_of_nonneg (sub_pos.mpr hc.2)
    (mul_nonneg hc.1.le hz)
  have eq : position c z * (1-c+c*z) = 2*c*z := (div_mul_cancel₀ _ hd.ne')
  exact ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.1.le) hz) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [hc.2]), by linear_combination eq⟩

theorem position_continuous {c : ℝ} (hc : c ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (position c) (Set.Icc 0 3) := by
  apply ContinuousOn.div (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  intro z hz
  exact (add_pos_of_pos_of_nonneg (sub_pos.mpr hc.2) (mul_nonneg hc.1.le hz.1)).ne'

theorem realize_ratios {s t : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ p : Point, a p = s ∧ b p = t := by
  let f := fun z => position s z + position t z + z
  have hf : ContinuousOn f (Set.Icc 0 3) :=
    ((position_continuous hs).add (position_continuous ht)).add continuousOn_id
  have h₀ : f 0 ≤ 3 := by norm_num [f,position]
  have h₃ : 3 ≤ f 3 := le_add_of_nonneg_left
    (add_nonneg (position_spec hs (by norm_num)).1 (position_spec ht (by norm_num)).1)
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc (by norm_num) hf (Set.mem_Icc.mpr ⟨h₀,h₃⟩)
  obtain ⟨hs₀,hs₂,es⟩ := position_spec hs hz.1
  obtain ⟨ht₀,ht₂,et⟩ := position_spec ht hz.1
  unfold f at eq
  let p : Point := ⟨(position s z,position t z),hs₀,hs₂,ht₀,ht₂,by
    change position s z + position t z ≤ 3
    linarith [hz.1]⟩
  have ez : Z p = z := by
    change 3 - position s z - position t z = z
    linarith
  refine ⟨p,(div_eq_iff (L_pos p).ne').mpr ?_,(div_eq_iff (R_pos p).ne').mpr ?_⟩
  · rw [L,ez]; exact es
  · rw [R,ez]; exact et

/-- Every strictly ordered configuration in the paper's coordinates
is obtained, with the required exceptional ratios. -/
theorem realize_interior {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∃ p : Point, u p = x ∧ v p = y ∧ a p = x/y ∧ b p = (1-y)/(1-x) := by
  let s := x/y
  let t := (1-y)/(1-x)
  have yp := hx.trans hxy
  have xp := sub_pos.mpr (hxy.trans hy)
  have hs : s ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hx yp,(div_lt_one yp).mpr hxy⟩
  have ht : t ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hy) xp,(div_lt_one xp).mpr (sub_lt_sub_left hxy _)⟩
  obtain ⟨p,ha,hb⟩ := realize_ratios hs ht
  have hn : 1-s*t ≠ 0 := (sub_pos.mpr (lt_trans (mul_lt_of_lt_one_right hs.1 ht.2) hs.2)).ne'
  obtain ⟨h₁,h₂⟩ := incidence p
  rw [ha] at h₁
  rw [hb] at h₂
  have h₃ : x = s*y := (div_mul_cancel₀ _ yp.ne').symm
  have h₄ : 1-y = t*(1-x) := (div_mul_cancel₀ _ xp.ne').symm
  have hu : u p = x := by
    apply mul_left_cancel₀ hn
    linear_combination h₁ - s*h₂ - h₃ + s*h₄
  rw [hu,← h₄] at h₂
  exact ⟨p,hu,sub_right_injective h₂,ha,hb⟩

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
