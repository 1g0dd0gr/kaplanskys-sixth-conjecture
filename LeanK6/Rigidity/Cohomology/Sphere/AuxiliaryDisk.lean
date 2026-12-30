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

public import LeanK6.Rigidity.Cohomology.Sphere.MatchedFrames

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open Topology

namespace Matched

variable {m n : ℕ}

structure Auxiliary (m n : ℕ) where
  c : ℂ
  r : ℝ
  radius : 1/4 < r
  right : ∀ z ∈ Metric.closedBall c r, (m : ℝ) - 1/2 ≤ z.re
  inside : ∀ i : Fin n, m ≤ i.val → dist ((origin n).val i) c < r - 1/4

def auxiliary (m n : ℕ) : Auxiliary m n := by
  let B : ℝ := 4 * (n : ℝ)^2 + 1
  let R : ℝ := m + B
  have hb : 0 < B := by unfold B; positivity
  refine ⟨R,B+1/2,by linarith,?_,?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hz
    have h := (Complex.re_le_norm _).trans hz
    rw [Complex.sub_re,Complex.ofReal_re] at h
    unfold R at h
    linarith
  intro i hi
  rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (by linarith),Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  change ((i.val : ℝ)-R) * ((i.val : ℝ)-R) + (i.val : ℝ)*i.val < _
  have hi' : (m : ℝ) ≤ i.val := by exact_mod_cast hi
  have hin : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have his : ((i.val : ℝ) - R)^2 ≤ B^2 := by
    have hlo : -(B : ℝ) ≤ (i.val : ℝ)-R := by unfold R; linarith
    have hhi : (i.val : ℝ)-R ≤ B := by
      unfold R B
      nlinarith [show 0 ≤ (m : ℝ) by positivity]
    exact sq_le_sq' hlo hhi
  have hn : (i.val : ℝ)^2 ≤ (n : ℝ)^2 := by gcongr
  have he : (n : ℝ)^2 < B / 2 := by unfold B; nlinarith
  nlinarith

namespace Auxiliary

variable (D : Auxiliary m n)

theorem added (i : Fin n) (h : m ≤ i.val) : (origin n).val i ∈ Metric.ball D.c D.r :=
  Metric.mem_ball.mpr ((D.inside i h).trans (sub_lt_self _ (by norm_num)))

theorem margin (i : Fin n) (h : m ≤ i.val) (z : ℂ)
    (hz : ‖z - (origin n).val i‖ ≤ 1/4) : z ∈ Metric.closedBall D.c D.r := by
  apply Metric.mem_closedBall.mpr
  apply (dist_triangle _ ((origin n).val i) _).trans
  rw [dist_eq_norm z]
  linarith [D.inside i h]

theorem disjoint (z : ℂ) (hz : z.re + 1 ≤ (m : ℝ)) :
    z ∉ Metric.closedBall D.c D.r := fun w => by linarith [D.right z w]

theorem separated (z w : ℂ) (hz : z ∈ Metric.closedBall D.c D.r)
    (hw : w.re + 1 ≤ (m : ℝ)) : 1/2 ≤ ‖z-w‖ := by
  apply le_trans _ (Complex.re_le_norm (z-w))
  rw [Complex.sub_re]
  linarith [D.right z hz]

end Auxiliary

variable {α : Type*} {p q : List α}
  {e : p.length ≤ q.length} {g : young p.get} {h : young q.get}
  {a : DiskPath p g} {b : DiskPath q h}

def Fixes (f : PlaneFamily I) (D : Auxiliary m n) : Prop :=
  ∀ t z, z ∈ Metric.closedBall D.c D.r → f.move t z = z

theorem follows_same (H : Pair e a b) {f : PlaneFamily I} (ha : Follows f a)
    (D : Auxiliary p.length q.length) (hf : Fixes f D) :
    Follows f b := by
  obtain ⟨r,hr,k⟩ := ha
  refine ⟨min r (1/4),lt_min hr (by norm_num),fun t i z hz => ?_⟩
  by_cases l : i.val < p.length
  · let j : Fin p.length := ⟨i.val,l⟩
    have eq : i = Fin.castLE e j := Fin.ext rfl
    rw [eq] at hz ⊢
    rw [germ,H.first,H.first_frame,k t j z ((le_min_iff.mp hz).1),germ]
    rfl
  have hi := le_of_not_gt l
  rw [hf t z (D.margin i hi _ (le_min_iff.mp hz).2),germ,
    H.last t i hi,H.last_frame t i hi,div_self (tangent_ne _ _),one_mul,add_sub_cancel]

theorem paired_isotopies (H : Pair e a b) (D : Auxiliary p.length q.length) :
    ∃ (A : Representative p g) (B : Representative q h),
      A.trail = a ∧ B.trail = b ∧ A.family = B.family ∧
      Fixes A.family D := by
  obtain ⟨A,hA,far⟩ := DiskIsotopy.exists_trail a
  have fix : Fixes A.family D :=
    fun t z hz => far t z fun u i => D.separated z _ hz (H.bounded u i)
  have hb : Follows A.family b := follows_same H (hA ▸ A.follows) D fix
  exact ⟨A,DiskIsotopy.realize A.start hb A.regular,hA,DiskIsotopy.realize_trail _ _ _,rfl,fix⟩

structure Common (e : p.length ≤ q.length) (D : Auxiliary p.length q.length)
    (A : Representative p g) (B : Representative q h) : Prop where
  same : ∀ t, A.sphere t = B.sphere t
  original : ∀ t i, center (A.trail t) i ∉ Metric.closedBall D.c D.r
  additional : ∀ t j, p.length ≤ j.val →
    center (B.trail t) j ∈ Metric.ball D.c D.r
  fixed : ∀ t z, z ∈ OnePoint.some '' Metric.closedBall D.c D.r → A.sphere t z = z
  motions : Pair e A.trail B.trail

theorem realize_extended {x : FramedLifts.Γ p} {y : FramedLifts.Γ q}
    (H : Extended e x y) (D : Auxiliary p.length q.length) :
    ∃ (g : young p.get) (h : young q.get) (A : Representative p g) (B : Representative q h),
      diskElement p A = x ∧ diskElement q B = y ∧ Common e D A B := by
  obtain ⟨g,h,a,b,ha,hb,pair⟩ := paths H
  obtain ⟨A,B,hA,hB,hs,hf⟩ := paired_isotopies pair D
  refine ⟨g,h,A,B,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [diskElement,hA,ha]
  · rw [diskElement,hB,hb]
  · intro t
    exact congrArg (fun f : PlaneFamily I => f.sphere t) hs
  · intro t i
    rw [hA]
    exact D.disjoint _ (pair.bounded t i)
  · intro t j hj
    rw [hB,pair.last t j hj]
    exact D.added _ hj
  · rintro t _ ⟨z,hz,rfl⟩
    exact congrArg OnePoint.some (hf t z hz)
  · rw [hA,hB]
    exact pair

end Matched

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
