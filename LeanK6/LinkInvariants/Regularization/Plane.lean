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

public import LeanK6.LinkInvariants.Regularization.Edges
public import LeanK6.LinkInvariants.Embeddings.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function Filter Topology

theorem plane_add (p q : E3) : plane (p + q) = plane p + plane q := by
  funext i
  fin_cases i <;> rfl

theorem plane_sub (p q : E3) : plane (p - q) = plane p - plane q := by
  funext i
  fin_cases i <;> rfl

theorem plane_smul (r : ℝ) (p : E3) : plane (r • p) = r • plane p := by
  funext i
  fin_cases i <;> rfl

theorem continuous_plane : Continuous plane := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [plane] <;> fun_prop

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3} {ε x y : ℝ}
  {i j : Vertex C n}

theorem plane_patch (w : Fin n → E3) (k : Fin n) (ε x : ℝ) :
    plane (patch w ε k x) = plane (w k) + (x - shoulder ε x) • plane (edgeVector w (k - 1)) +
      shoulder ε x • plane (edgeVector w k) := by
  simp only [patch, plane_add, plane_sub, plane_smul]
  module

theorem plane_patch_injective {w : Fin n → E3} (h : ProjectedRegular w) (k : Fin n) (ε : ℝ) :
    Injective (plane ∘ patch w ε k) := by
  intro x y he
  rw [comp_apply, comp_apply, plane_patch, plane_patch] at he
  have hi := h (k - 1)
  rw [sub_add_cancel] at hi
  let a := ![(x - shoulder ε x) - (y - shoulder ε y), shoulder ε x - shoulder ε y]
  have hb : ∀ i, a i = 0 := by
    apply Fintype.linearIndependent_iff.mp (plane_independent hi)
    simp [a, Fin.sum_univ_succ]
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) he
  have h₀ : (x - shoulder ε x) - (y - shoulder ε y) = 0 := hb 0
  have h₁ : shoulder ε x - shoulder ε y = 0 := hb 1
  linarith

def vertex (v : C → Fin n → E3) (i : Vertex C n) : E3 := v i.1 i.2

def arc (v : C → Fin n → E3) (i : Vertex C n) (ε x : ℝ) : E3 := patch (v i.1) ε i.2 x

@[simp] theorem arc_zero (v : C → Fin n → E3) (i : Vertex C n) : arc v i 0 0 = vertex v i := by
  simp [arc, patch, vertex]

omit [NeZero n] in
theorem vertex_half {a b : Vertex C n} (hv : xyRegular v) (hab : a ≠ b) (hx : x < 1)
    (he : plane (vertex v i) = plane (blend (vertex v a) (vertex v b) x)) : i = a := by
  have hx' : xCoord v i = (1 - x) * xCoord v a + x * xCoord v b := congrFun he 0
  have hy' : yCoord v i = (1 - x) * yCoord v a + x * yCoord v b := congrFun he 1
  have r : Regular (xCoord v) (yCoord v) := hv
  have hne : yCoord v b - yCoord v a ≠ 0 := sub_ne_zero.mpr (r.inj.ne hab).symm
  by_contra hia
  have hib : i ≠ b := by
    rintro rfl
    apply (mul_ne_zero (sub_ne_zero.mpr hx.ne') hne)
    linarith
  apply r.triple a b i hab (Ne.symm hia) hib.symm
  rw [xAt, LinkPosition.slope, hx', hy']
  field_simp
  ring

theorem vertex_arc (hv : xyRegular v) (hn : 3 ≤ n) (hy : |y| ≤ 1 / 2)
    (he : plane (vertex v i) = plane (arc v j 0 y)) : i = j := by
  obtain ⟨c,k⟩ := j
  have h := cycle_noShort C hn
  unfold arc at he
  rcases le_total 0 y with ha | ha
  · rw [patch_right _ _ le_rfl ha] at he
    exact vertex_half hv (h.step (c,k)) (by linarith [(abs_le.mp hy).2]) he
  · rw [patch_left _ _ le_rfl (by simpa using ha)] at he
    have hb : (c,k) ≠ (c,k-1) := by
      have h' := h.step (c,k-1)
      rw [cycle_apply, sub_add_cancel] at h'
      exact h'.symm
    have hs : blend (v c (k - 1)) (v c k) (1 + y) = blend (v c k) (v c (k - 1)) (-y) := by
      unfold blend
      module
    dsimp only at he
    rw [hs] at he
    exact vertex_half hv hb (by linarith [(abs_le.mp hy).1]) he

end LeanK6.Divisibility.Regularization
