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

public import LeanK6.LinkInvariants.CrossingSequence.Crossing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SweepRead
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function Annulus Annulus.Leg Radial Spatial LinkPosition
open scoped Classical
variable {m n : ℕ} [NeZero n] {g : Equiv.Perm (Fin m)} {b : SpatialBraid.Travel g} {i j : Fin m}
    {s t u r a d ε x y z : ℝ} {C : Type*} {D : Type}
    {es : List (SpatialBraid.Event m)} {e : SpatialBraid.Event m} {A B : Leg m}
    {P : Leg m → ℝ → E3} {v : C → Fin n → E3}
    {p q w : Vertex C n} {Y : SpatialBraid.Event m → ℝ}

theorem reaches {p' : Vertex C n} (h : Polygon v) (a : node v w ∈ piece v p)
    (d : Incident (cycle C n) w q p') : p = q ∨ p = p' := by
  have k : p = (cycle C n).symm w ∨ p = w :=
    (node_in_piece h a).symm.imp_left (fun e => (cycle C n).eq_symm_apply.mpr e)
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  · exact k.symm

theorem ray [Finite C] (r : Rising P) (hs : s ∈ core)
    (u : P A s = node v w) :
    (∃ t ∈ core, P A t 1 < yCoord v w ∧ ∀ p, P A t ∈ piece v p → node v w ∈ piece v p) ∧
    (∃ t ∈ core, yCoord v w < P A t 1 ∧ ∀ p, P A t ∈ piece v p → node v w ∈ piece v p) := by
  have a := support v (P A s)
  rw [u] at a
  have d := ((r.continuous A).tendsto s)
  rw [u] at d
  have q := (isOpen_Ioo.eventually_mem hs).and (d.eventually a)
  have e : P A s 1 = yCoord v w := by rw [u,node_y]
  constructor
  · obtain ⟨t,t₀,t₁,t₂⟩ := ((show ∀ᶠ t in 𝓝[<] s, t < s from self_mem_nhdsWithin).and
      (q.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,t₁,(r.mono A (Ioo_subset_Icc_self t₁) (Ioo_subset_Icc_self hs) t₀).trans_eq e,t₂⟩
  · obtain ⟨t,t₀,t₁,t₂⟩ := ((show ∀ᶠ t in 𝓝[>] s, s < t from self_mem_nhdsWithin).and
      (q.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨t,t₁,e.symm.trans_lt (r.mono A (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self t₁) t₀),t₂⟩

theorem piece_below (u : P A t ∈ piece v p) (e : P A t 1 < y) :
    Below (cycle C n) (yCoord v) p y := by
  obtain ⟨r,⟨l,s⟩,h⟩ := u
  rw [← h,point_y,coord] at e
  unfold Below
  by_contra! a
  linarith only [e,mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr s),mul_le_mul_of_nonneg_left a.2 l]

theorem piece_above (u : P A t ∈ piece v p) (e : y < P A t 1) :
    Above (cycle C n) (yCoord v) p y := by
  obtain ⟨r,⟨l,s⟩,h⟩ := u
  rw [← h,point_y,coord] at e
  unfold Above
  by_contra! a
  linarith only [e,mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr s),mul_le_mul_of_nonneg_left a.2 l]

theorem end_not_both (h : Slabs.EndsAt (cycle C n) w p) (a : Above (cycle C n) (yCoord v) p (yCoord v w))
    (d : Below (cycle C n) (yCoord v) p (yCoord v w)) : False := by
  have g := active_iff.mpr ⟨d,a⟩
  exact h.elim (fun e => g.ne_second (congrArg _ e.symm)) (fun e => g.ne_first (congrArg _ e.symm))

theorem vertex_tip (h : Fitted P v) [Finite C] (r : Rising P)
    (a : Incident (cycle C n) w p q)
    (e : (Above (cycle C n) (yCoord v) p (yCoord v w) ∧ Above (cycle C n) (yCoord v) q (yCoord v w)) ∨
      (Below (cycle C n) (yCoord v) p (yCoord v w) ∧ Below (cycle C n) (yCoord v) q (yCoord v w))) :
    ∃ A, P A (-(1/4)) = node v w ∨ P A (1/4) = node v w := by
  obtain ⟨A,s,hs,u⟩ := h.at_vertex w
  rcases band_split hs with rfl|rfl|m
  · exact ⟨A,.inl u⟩
  · exact ⟨A,.inr u⟩
  rcases e with e|e
  · obtain ⟨t,ht,y,k⟩ := (ray r m u).1
    obtain ⟨i,g⟩ := h.piece A (Ioo_subset_Icc_self ht)
    have b := piece_below g y
    rcases reaches h.polygon (k i g) a with rfl|rfl
    · exact (end_not_both a.first e.1 b).elim
    · exact (end_not_both a.second e.2 b).elim
  · obtain ⟨t,ht,y,k⟩ := (ray r m u).2
    obtain ⟨i,g⟩ := h.piece A (Ioo_subset_Icc_self ht)
    have b := piece_above g y
    rcases reaches h.polygon (k i g) a with rfl|rfl
    · exact (end_not_both a.first b e.1).elim
    · exact (end_not_both a.second b e.2).elim

end LeanK6.Divisibility.SweepRead
end

