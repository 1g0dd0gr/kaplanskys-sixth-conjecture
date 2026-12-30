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
public import LeanK6.SphereIntegrality.NormDeformations.LocalPlane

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
open Set HarmonicMaps Module Pieces
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {F : ℂ → Bld K W n} {w : ι → ℂ} {p : ℂ} {R T : ℝ} {B : Pieces K W ι}

theorem diameter_eq (b : ∀ t ∈ Icc (-1:ℝ) 1, FlatAt F w (t • p) B)
    (i : ι) (u : W) (m : u ∈ B.space i) (ne : u ≠ 0)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    logN (F (x • p)) u = logN (F 0) u + ⟪x • p,w i⟫ := by
  refine interval_propagate (fun t => logN (F (t • p)) u = logN (F 0) u + ⟪t • p,w i⟫)
    ?_ (x := 0) (by simp) hx (by simp)
  intro t ht
  have c : Continuous (fun s : ℝ => s • p) := by fun_prop
  filter_upwards [((c.tendsto t).eventually (b t ht)).filter_mono nhdsWithin_le_nhds] with s hs
  have r := hs.2.log m ne
  rw [inner_sub_left] at r
  constructor <;> intro e <;> linarith

theorem FlatDisk.diameter (h : FlatDisk F w T)
    (hp : ‖p‖ < T) (inj : Function.Injective fun i => ⟪p,w i⟫) :
    ∃ B, ∀ t ∈ Icc (-1:ℝ) 1, FlatAt F w (t • p) B := by
  classical
  have apt (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ∃ D, FlatAt F w (t • p) D := by
    apply h
    rw [norm_smul,Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ht)) hp
  have : Nonempty (Pieces K W ι) := (apt 0 (by simp)).nonempty
  choose! P law using apt
  let s := fun i => ⟪p,w i⟫
  let L := fun t : ℝ => F (t • p)
  obtain ⟨ε,e,g⟩ := gap_exists_pos s
  have step (a b : ℝ) (ha : -1 ≤ a) (ab : a ≤ b) (hb : b ≤ 1) :
      Advance s (P a) (P b) (L a) (L b) ∧ Advance (-s) (P b) (P a) (L b) (L a) :=
    bands_forward inj g ab P fun t ht => (law t ⟨ha.trans ht.1,ht.2.trans hb⟩).bands e.le
  obtain ⟨B,k⟩ := fixed_decomposition inj (law 0 (by simp)).ortho
    (step (-1) 0 le_rfl (by norm_num) zero_le_one).1
    (step 0 1 (by norm_num) zero_le_one le_rfl).2
  refine ⟨B, fun t ht => ?_⟩
  exact (law t ht).exchange (k _ _ (law t ht).ortho (step (-1) t le_rfl ht.1 ht.2).1
    (step t 1 ht.1 ht.2 le_rfl).2).2

theorem FlatDisk.inner (h : FlatDisk F w T)
    (hp : ‖p‖ < T) (b : ∀ t ∈ Icc (-1:ℝ) 1, FlatAt F w (t • p) B)
    (sep : ∀ i j, i ≠ j → R * ‖w j - w i‖ < |⟪p,w j - w i⟫|)
    (bnd : R < T) (v : ℂ) (hv : ‖v‖ ≤ R) :
    B.Ortho (F v) ∧ B.Shifts (F 0) (F v) (fun i => ⟪v,w i⟫) := by
  have h₀ : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; exact (norm_nonneg _).trans_lt hp
  have d₀ : FlatAt F w 0 B := by simpa using b 0 (by simp)
  obtain ⟨D,d⟩ := h v (hv.trans_lt bnd)
  have key (i : ι) (u : W) (m : u ∈ B.space i) (ne : u ≠ 0)
      (j : ι) (hj : (F v).val (D.atIndex j u) = (F v).val u) :
      j = i ∧ logN (F v) u = logN (F 0) u + ⟪v,w i⟫ := by
    have lower := h.support h₀ d₀ ne (i := i) (by rw [B.fixed m]) v (hv.trans_lt bnd)
    rw [sub_zero] at lower
    have right := h.support (hv.trans_lt bnd) d ne hj p hp
    have left := h.support (hv.trans_lt bnd) d ne hj (-p) (by rwa [norm_neg])
    have a := diameter_eq b i u m ne 1 (by simp)
    have c := diameter_eq b i u m ne (-1) (by simp)
    simp only [one_smul,neg_smul,inner_sub_left,inner_neg_left] at left right a c
    have eq : j = i := by
      by_contra e
      have y := sep i j (Ne.symm e)
      have l := (real_inner_le_norm v (w j - w i)).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
      rw [inner_sub_right] at l y
      rcases lt_abs.mp y with f|f <;> linarith
    subst j
    exact ⟨rfl,by linarith⟩
  refine ⟨(from_pure d.ortho (D := B) (fun i u m ne j hj => (key i u m ne j hj).1)).1,
    shifts_of_log fun i u m ne => ?_⟩
  obtain ⟨j,hj⟩ := d.ortho.peak ne
  exact (key i u m ne j hj).2

theorem FlatDisk.frame (h : FlatDisk F w (wideRadius n R)) (r : 0 ≤ R)
    (m : Fintype.card ι ≤ n) (inj : Function.Injective w) :
    ∃ (b : Basis (Fin n) K W) (a : Fin n → ℝ) (f : Fin n → ι),
      ∀ v, ‖v‖ ≤ R → (F v).val = wnorm b (fun j => a j + ⟪v,w (f j)⟫) := by
  obtain ⟨p,hp,i,sep⟩ := long_direction r m inj
  obtain ⟨B,k⟩ := h.diameter hp i
  have o : B.Ortho (F 0) := by simpa using (k 0 (by simp)).ortho
  obtain ⟨b,a,f,_,_,u⟩ := o.frame
  refine ⟨b,a,f,fun v hv => ?_⟩
  obtain ⟨e,s⟩ := h.inner hp k sep (wide_large n r) v hv
  exact congrArg Subtype.val (s.unique (u _).2 e (u (fun i => ⟪v,w i⟫)).1)


theorem FlatDisk.frame_any (h : FlatDisk F w (wideRadius n R)) (r : 0 ≤ R)
    (m : Fintype.card ι ≤ n) :
    ∃ (b : Basis (Fin n) K W) (a : Fin n → ℝ) (f : Fin n → ι),
      ∀ v, ‖v‖ ≤ R → (F v).val = wnorm b (fun j => a j + ⟪v,w (f j)⟫) := by
  classical
  let _ : Fintype (Set.range w) := (Set.finite_range w).fintype
  let q : Set.range w → ℂ := Subtype.val
  let g : ι → Set.range w := Set.rangeFactorization w
  have hd : FlatDisk F q (wideRadius n R) := by
    intro v hv
    obtain ⟨D,hd⟩ := h _ hv
    refine ⟨D.group g,?_⟩
    filter_upwards [hd] with y hy
    exact ⟨hy.1.group g,Shifts.group hd.ortho hy.1 g (fun i => ⟪y-v,q i⟫) hy.2⟩
  have card := Fintype.card_le_of_surjective g Set.rangeFactorization_surjective
  obtain ⟨b,a,f,k⟩ := hd.frame r (card.trans m) Subtype.val_injective
  choose j e using fun i => (f i).property
  refine ⟨b,a,j,fun v hv => ?_⟩
  simp only [e]
  exact k v hv

end Tilt
end SphereIntegrality
end
