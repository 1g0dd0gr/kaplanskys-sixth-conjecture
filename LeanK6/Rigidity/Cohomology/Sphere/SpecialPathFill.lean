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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialPathMap
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Exact prescribed endpoints are recovered by paths in the fibres of
the affine chart. A single large pole avoids a finite family of compact
complex trajectories. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Endpoint
open LeanK6.PeriodMaps.Sphere.ColoredDisk
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

theorem exists_common_pole {ι : Type*} [Fintype ι] (z : ι → C(I,ℂ))
    (S : Finset ℂ) : ∃ c : ℂ, c ∉ S ∧ ∀ i t, c ≠ z i t := by
  classical
  let R := 1 + (∑ i, ‖z i‖) + ∑ w ∈ S, ‖w‖
  have sum1 : 0 ≤ ∑ i, ‖z i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have sum2 : 0 ≤ ∑ w ∈ S, ‖w‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have rp : 0 ≤ R := by dsimp [R]; linarith
  let c := Complex.ofReal R
  have hc : ‖c‖ = R := by
    change ‖Complex.ofReal R‖ = R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg rp]
  refine ⟨c,fun h => ?_,fun i t e => ?_⟩
  · have le : ‖c‖ ≤ ∑ w ∈ S, ‖w‖ := Finset.single_le_sum (f:=fun w:ℂ => ‖w‖) (fun _ _ => norm_nonneg _) h
    rw [hc] at le
    dsimp [R] at le
    linarith
  · have le : ‖z i‖ ≤ ∑ i, ‖z i‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have lt : ‖z i t‖ < R := (ContinuousMap.norm_coe_le_norm _ _).trans_lt
      (le.trans_lt (by dsimp [R]; linarith))
    rw [←e,hc] at lt
    exact (lt_irrefl _ lt)

theorem complex_complement_pathConnected {S : Set ℂ} (h : S.Countable) :
    IsPathConnected Sᶜ := by
  apply h.isPathConnected_compl_of_one_lt_rank
  rw [←Module.finrank_eq_rank,Complex.finrank_real_complex]
  norm_num

section Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (u : C(X,Y))

/-- Any two points of a nonempty fibre are joined inside that fibre. -/
def FibrePaths : Prop :=
  ∀ a b : X, u a = u b → ∃ p : Path a b, ∀ t : I, u (p t) = u a

theorem fibrePaths_of_connected (h : ∀ a : X, IsPathConnected (u ⁻¹' {u a})) :
    FibrePaths u := by
  intro a b e
  obtain ⟨p,hp⟩ := (h a).joinedIn a rfl b e.symm
  exact ⟨p,hp⟩

/-- Every path has a pointwise lift with some endpoints. -/
def UnbasedLifts : Prop :=
  ∀ {s t : Y} (p : Path s t), ∃ (a b : X) (v : Path a b), ∀ t:I, u (v t) = p t

theorem unbasedLifts_of_common_pole {ι : Type*} [Fintype ι]
    (z : ι → C(Y,ℂ)) (S : Finset ℂ)
    (sectionAt : ∀c ∉ S, ∃ v : C({y : Y // ∀i, c ≠ z i y},X), ∀y, u (v y) = y.val) :
    UnbasedLifts u := by
  intro s t p
  obtain ⟨c,hc,avoid⟩ := exists_common_pole (fun i => (z i).comp p.toContinuousMap) S
  obtain ⟨v,eq⟩ := sectionAt c hc
  let lift : C(I,X) := v.comp ⟨fun t => ⟨p t,fun i => avoid i t⟩,
    p.continuous.subtype_mk _⟩
  exact ⟨lift 0,lift 1,⟨lift,rfl,rfl⟩,fun _ => eq _⟩

theorem joined_lift (fibres : FibrePaths u) (lifts : UnbasedLifts u)
    {s t : Y} (p : Path s t) (a b : X) (hs : s = u a) (ht : t = u b) :
    ∃ v : Path a b, ((v.map u.continuous).cast hs ht).Homotopic p := by
  obtain ⟨a',b',v,hv⟩ := lifts p
  have ea0 : u a' = s := by simpa only [v.source,p.source] using hv 0
  have eb0 : u b' = t := by simpa only [v.target,p.target] using hv 1
  have ea : u a = u a' := hs.symm.trans ea0.symm
  have eb : u b' = u b := eb0.trans ht
  obtain ⟨r,hr⟩ := fibres a a' ea
  obtain ⟨q,hq⟩ := fibres b' b eb
  let w := (r.trans v).trans q
  have eq : (w.map u.continuous).cast hs ht = ((Path.refl s).trans p).trans (Path.refl t) := by
    apply Path.ext
    funext x
    simp only [w,Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
    split
    · split
      · exact (hr _).trans hs.symm
      · exact hv _
    · exact (hq _).trans (eb.trans ht.symm)
  refine ⟨w,?_⟩
  rw [eq]
  exact ((show ((Path.refl s).trans p).Homotopic p from
    ⟨Path.Homotopy.reflTrans p⟩).hcomp (Path.Homotopic.refl (Path.refl t))).trans
    ⟨Path.Homotopy.transRefl p⟩

end Fibres

variable {α : Type*} (p : List α) {F : Type} [TopologicalSpace F] [T2Space F]
  (A : Action (young p.get) F) (u : C(FramedLifts.Ordered p.length,F))
  (h : ∀g x, u (FramedLifts.relabel g.val x) = A.move g (u x))
  (y : SL (Fin p.length))

theorem affine_push_surjective_of_fibres (fibres : FibrePaths u) (lifts : UnbasedLifts u) :
    Function.Surjective (affine_push p A u h y) :=
  affine_push_surjective p A u h y fun g b =>
    joined_lift u fibres lifts b (affineSource p) (FramedLifts.relabel g.val (affineSource p))
      rfl (h g (affineSource p)).symm

end LeanK6.PeriodMaps.Sphere.Geo.Special
end
