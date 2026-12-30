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
public import LeanK6.SphereIntegrality.LocalDecompositions.Differentials

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q : Pieces K W ι} {N M : Bld K W n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Bld K W n} {α : ι → Covec E} {x : E} {U : Set E} {ε : ℝ}

namespace Pieces
variable {κ : Type} [Fintype κ] {B : Pieces K W κ} {β : κ → Covec E}

theorem Approx.one_side (h : D.Approx F α U ε) (u : U ∈ 𝓝 x)
    (s : B.Strict F x β) {i : ι} {k : κ} {a : W}
    (m : a ∈ B.space k) (ne : a ≠ 0)
    (p : (F x).val (D.atIndex i a) = (F x).val a) (w : E) :
    α i w - β k w ≤ ε*‖w‖ := by
  have e := active_ne ne p
  have z : logN (F x) (D.atIndex i a) = logN (F x) a := congrArg Real.log p
  have lim (δ : ℝ) (δ₀ : 0 < δ) : α i w - β k w ≤ ε*‖w‖+δ*‖w‖ := by
    obtain ⟨V,v,b⟩ := s δ δ₀
    have c : Tendsto (fun t : ℝ => x+t • w) (𝓝[>] 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using
        (show Continuous (fun t : ℝ => x+t • w) by fun_prop).continuousWithinAt
          (s := Set.Ioi 0) (x := 0) |>.tendsto
    have r : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,l,f,g⟩ := (r.and (c.eventually (inter_mem u v))).exists
    have d := h.est _ f _ (mem_of_mem_nhds u) i _ (D.mem _ _) e
    have j := b.est _ g _ (mem_of_mem_nhds v) k a m ne
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg l.le,map_smul,smul_eq_mul] at d j
    have y := logN_mono _ e (h.ortho _ f i a)
    apply (mul_le_mul_iff_right₀ l).mp
    linarith only [y,z,(abs_le.mp d).1,(abs_le.mp j).2]
  have l : Tendsto (fun t : ℝ => ε*‖w‖+t*‖w‖) (𝓝[>] 0) (𝓝 (ε*‖w‖)) := by
    simpa only [zero_mul,add_zero] using
      (show Continuous (fun t : ℝ => ε*‖w‖+t*‖w‖) by fun_prop).continuousWithinAt
        (s := Set.Ioi 0) (x := 0) |>.tendsto
  exact ge_of_tendsto l (mem_of_superset self_mem_nhdsWithin lim)

theorem Approx.active (h : D.Approx F α U ε) (e : 0 ≤ ε) (u : U ∈ 𝓝 x)
    (s : B.Strict F x β) {i : ι} {k : κ} {a : W}
    (m : a ∈ B.space k) (ne : a ≠ 0)
    (p : (F x).val (D.atIndex i a) = (F x).val a) :
    ‖α i - β k‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ e
  intro w
  rw [Real.norm_eq_abs]
  change |α i w - β k w| ≤ _
  have z := h.one_side u s m ne p (-w)
  rw [map_neg,map_neg,norm_neg] at z
  exact abs_le.mpr ⟨by linarith,h.one_side u s m ne p w⟩

theorem Strict.active (h : D.Strict F x α) (s : B.Strict F x β)
    {i : ι} {k : κ} {a : W} (m : a ∈ B.space k) (ne : a ≠ 0)
    (p : (F x).val (D.atIndex i a) = (F x).val a) : α i = β k := by
  by_contra z
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr z)
  obtain ⟨U,u,h'⟩ := h _ (half_pos b)
  exact (half_lt_self b).not_ge (h'.active (half_pos b).le u s m ne p)

def Full (D : Pieces K W ι) : Prop := ∀ i, ∃ u, u ∈ D.space i ∧ u ≠ 0

theorem Strict.matches (h : D.Strict F x α) (s : Q.Strict F x α)
    (i : Function.Injective α) : D.Matches Q (F x) := by
  apply matches_of_pure h.ortho.self_of_nhds
  intro a b ne u hu p
  exact (s.ortho.self_of_nhds b u).lt_of_ne fun e => ne (i (s.active h hu p e).symm)

theorem Strict.hit (h : D.Strict F x α) (s : B.Strict F x β) (m : B.Full)
    (k : κ) : ∃ i, α i = β k := by
  obtain ⟨a,r,d⟩ := m k
  obtain ⟨i,p⟩ := h.ortho.self_of_nhds.peak d
  exact ⟨i,h.active s r d p⟩

theorem Ortho.matches_group [DecidableEq ι] (d : D.Ortho N) (h : B.Ortho N) (f : κ → ι)
    (e : ∀ k i, ∀ a, a ∈ B.space k → a ≠ 0 → N.val (D.atIndex i a) = N.val a → f k = i) :
    (B.group f).Matches D N := by
  apply matches_of_pure (h.group f)
  intro i j ne a ma na
  conv_lhs => rw [B.space_of_hit f i ma,map_sum]
  refine mag_sum_lt N (mag_pos N na) fun k hk => ?_
  have r := (Finset.mem_filter.mp hk).2
  by_cases z : B.atIndex k a = 0
  · rw [z,map_zero,mag_zero]; exact mag_pos N na
  exact ((d j _).lt_of_ne fun u =>
    ne (r.symm.trans (e k j _ (B.mem _ _) z u))).trans_le (h k a)

theorem Approx.assign [DecidableEq ι] (h : D.Approx F α U ε) (e : 0 ≤ ε)
    (gap : ∀ i j, ‖α i-α j‖ ≤ ε+ε → i = j) (u : U ∈ 𝓝 x) (s : B.Strict F x β)
    (m : B.Full) : ∃ f : κ → ι, (∀ k, ‖α (f k) - β k‖ ≤ ε) ∧
      (B.group f).Matches D (F x) := by
  have d := h.ortho x (mem_of_mem_nhds u)
  have a (k : κ) : ∃ i, ‖α i - β k‖ ≤ ε := by
    obtain ⟨v,y,p⟩ := m k
    obtain ⟨i,eq⟩ := d.peak p
    exact ⟨i,h.active e u s y p eq⟩
  choose f r using a
  refine ⟨f,r,d.matches_group s.ortho.self_of_nhds f (fun k i v y p eq => gap _ _ ?_)⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (β k) _).trans
    (add_le_add (r _) (by rw [norm_sub_rev]; exact h.active e u s y p eq))

end Pieces

end Tilt
end SphereIntegrality
end
