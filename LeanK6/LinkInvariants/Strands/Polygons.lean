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

public import LeanK6.LinkInvariants.Strands.Closed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

open Spatial Regularization
variable [NeZero n] {v w : C → Fin n → E3} {j : Fin n}

def net (v : C → Fin n → E3) (col : C → D) : Pattern D :=
  drawing (uncurry v) (uncurry v ∘ cycle C n) (col ∘ Prod.fst)

theorem segment_formula (v : Fin n → E3) (m : t ∈ Ico (0:ℝ) 1) (j : Fin n) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), polygonFin v ((j.val+t)/n+r) =
      polygonFin v ((j.val+t)/n) + (r*n) • (v (j+1) - v j) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr m.2) h)] with r g
  have b : t + r*n ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg m.1 (mul_pos g.1 h).le,by linarith [(lt_div_iff₀ h).mp g.2]⟩
  have e : ((j.val:ℝ)+t)/n+r = (j.val + (t+r*n))/n := by field_simp;ring
  rw [e,polygonFin_edge _ _ b,polygonFin_edge _ _ ⟨m.1,m.2.le⟩,blend_step]

theorem starts_line (v : Fin n → E3) (j : Fin n) (m : t ∈ Ico (0:ℝ) 1)
    (a : ∃ k : ℤ, s = (j.val+t)/n+k) (z : E3) :
    Starts (polygonFin v) s z ↔ ∃ q : ℝ, 0 < q ∧ q • z = v (j+1) - v j := by
  obtain ⟨k,rfl⟩ := a
  have h : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u : ∀ᶠ r in 𝓝[>] (0:ℝ), polygonFin v ((j.val+t)/n+k+r) =
      polygonFin v ((j.val+t)/n+k) + (r*n) • (v (j+1) - v j) := by
    filter_upwards [segment_formula v m j] with r p
    rw [add_right_comm,periodic_add_int (periodic_polygonFin _),
      periodic_add_int (periodic_polygonFin _),p]
  constructor
  · rintro ⟨q,p,g⟩
    obtain ⟨r,a,b,e⟩ := (g.and (u.and self_mem_nhdsWithin)).exists
    have y := add_left_cancel (a.symm.trans b)
    rw [mul_smul,mul_smul] at y
    have k := smul_right_injective _ (ne_of_gt e) y
    refine ⟨q/n,div_pos p h,?_⟩
    rw [div_eq_inv_mul,mul_smul,k,inv_smul_smul₀ h.ne']
  rintro ⟨q,p,r⟩
  refine ⟨n*q,mul_pos h p,?_⟩
  filter_upwards [u] with a b
  rw [b,← r,← mul_smul,mul_assoc]

theorem arc_starts (e : Embedded (fun c => polygonFin (v c))) (c : C) (s : ℝ) :
    ∃ j : Fin n, ∃ t ∈ Ico (0:ℝ) 1,
      polygonFin (v c) s = blend (v c j) (v c (j+1)) t ∧
      ∀ z, Starts (polygonFin (v c)) s z ↔ ∃ q : ℝ, 0 < q ∧ q • z = v c (j+1) - v c j := by
  obtain ⟨j,t,u,a⟩ := polygonFin_cover (v c) s
  exact ⟨j,t,u,a,starts_line _ _ u (e c c s _
    (a.trans (polygonFin_edge _ _ ⟨u.1,u.2.le⟩).symm)).2⟩

theorem polygon_marks (e : Embedded (fun c => polygonFin (v c))) (col : C → D) :
    marks (fun c => polygonFin (v c)) col = net v col := by
  funext d x z
  apply propext
  constructor
  · rintro ⟨c,s,rfl,rfl,h⟩
    obtain ⟨j,t,p,q,u⟩ := arc_starts e c s
    exact ⟨(c,j),rfl,⟨t,p,q.symm⟩,(u z).mp h⟩
  rintro ⟨⟨c,j⟩,rfl,⟨t,p,rfl⟩,u⟩
  exact ⟨c,_,rfl,polygonFin_edge (v c) j ⟨p.1,p.2.le⟩,
    (starts_line _ _ p ⟨0,by simp⟩ _).mpr u⟩

end LeanK6.Divisibility.Strands
end

