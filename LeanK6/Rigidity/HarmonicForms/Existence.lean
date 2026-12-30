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

public import LeanK6.Rigidity.HarmonicForms.Blow

@[expose] public section

set_option autoImplicit false

/-! §4.1. Every irreducible representation admits an equivariant
metric with zero tension. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

/-- The dual of an irreducible representation is irreducible. -/
theorem Pair.Irred.flip {Γ : Type} [Group Γ] {P : Pair Γ J} (iso : ∀ v w, ⟪J v,J w⟫ = ⟪v,w⟫)
    (h : P.Irred) : P.flip.Irred := by
  intro S hS hJ
  have inj : Function.Injective J := (injective_iff_map_eq_zero J).mpr fun v hv => by
    have := iso v v
    rw [hv,inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have onto : ∀ v ∈ S, ∃ w ∈ S, J w = v := by
    let j : S →ₗ[ℝ] S := (J : E →ₗ[ℝ] E).restrict hJ
    have ij : Function.Injective j := fun a b hab => Subtype.ext (inj (congrArg Subtype.val hab))
    have sj := LinearMap.injective_iff_surjective.mp ij
    intro v hv
    obtain ⟨w,hw⟩ := sj ⟨v,hv⟩
    exact ⟨w.1,w.2,congrArg Subtype.val hw⟩
  rcases h Sᗮ (fun g v hv => (Submodule.mem_orthogonal _ _).mpr fun u hu => by
      have e : P.ρ' g (P.ρ' g⁻¹ u) = u := Net.rep_inv' (ρ := P.ρ') g u
      rw [← e,real_inner_comm,P.dual,real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hv _ (hS g⁻¹ u hu)) (fun v hv =>
      (Submodule.mem_orthogonal _ _).mpr fun u hu => by
        obtain ⟨w,hw,rfl⟩ := onto u hu
        rw [iso]; exact (Submodule.mem_orthogonal _ _).mp hv w hw) with b | t
  · exact Or.inr (Submodule.orthogonal_eq_bot_iff.mp b)
  · left
    rw [← Submodule.orthogonal_orthogonal S,t,Submodule.top_orthogonal_eq_bot]

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W} {P : Pair Γ J}

variable (N P) in
/-- A smooth equivariant metric. -/
theorem exists_start : ∃ H : N.sect P.twist, ∀ p, H.1 p ∈ Pos J := by
  classical
  let u : Form J := Form.mk (1 : E →L[ℝ] E) (fun _ _ => rfl) fun _ => rfl
  have uf : ∀ w : E, ⟪op u w,w⟫ = ‖w‖^2 := fun w => real_inner_self_eq_norm_sq w
  have hb : Bump (fun x => bump₁ W x • u) := ⟨(bump₁ W).contDiff.smul contDiff_const,
    fun x hx => by beta_reduce; rw [bump₁_bump.2 x hx,zero_smul]⟩
  let ℓ : E → Form J →L[ℝ] ℝ := fun w =>
    ((innerSL ℝ).flip w).comp ((ContinuousLinearMap.apply ℝ E w).comp op)
  have value : ∀ i p w, ⟪op (N.av P.twist i (fun x => bump₁ W x • u) p) w,w⟫ =
      ∑ᶠ g : Γ, N.ext i (bump₁ W) (g⁻¹ • p)*‖P.ρ g⁻¹ w‖^2 := by
    intro i p w
    have m := ((ℓ w).toLinearMap.toAddMonoidHom).map_finsum
      (av_support (ρ := P.twist) i (fun x => bump₁ W x • u) p)
    refine Eq.trans m (finsum_congr fun g => ?_)
    change ⟪op (P.twist g (N.ext i (fun x => bump₁ W x • u) (g⁻¹ • p))) w,w⟫ = _
    rw [P.twist_form]
    by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • p
    · obtain ⟨x,hx,ex⟩ := ex
      rw [← ex,ext_at i _ hx,ext_at i _ hx,Rotations.total,Rotations.total,← Finset.sum_smul,
        op_smul,real_inner_smul_left,uf]
    · push Not at ex
      rw [ext_none i _ ex,ext_none i _ ex,zero_mul,op_zero,inner_zero_left]
  have fin : ∀ i p w, (Function.support fun g : Γ =>
      N.ext i (bump₁ W) (g⁻¹ • p)*‖P.ρ g⁻¹ w‖^2).Finite := fun i p w =>
    (N.av_support (ρ := (1 : Γ →* (ℝ →L[ℝ] ℝ))) i (bump₁ W) p).subset fun g hg h0 => hg (by
      change N.ext i (bump₁ W) (g⁻¹ • p) = 0 at h0
      beta_reduce; rw [h0,zero_mul])
  let H : N.sect P.twist := ∑ i, avS P.twist i _ hb
  refine ⟨H,fun p w w0 => ?_⟩
  have Hv : ⟪op (H.1 p) w,w⟫ = ∑ i, ∑ᶠ g : Γ,
      N.ext i (bump₁ W) (g⁻¹ • p)*‖P.ρ g⁻¹ w‖^2 := by
    have e : H.1 p = ∑ i, N.av P.twist i (fun x => bump₁ W x • u) p := by
      change (∑ i, avS P.twist i _ hb : N.sect P.twist).1 p = _
      rw [Submodule.coe_sum,Finset.sum_apply]; rfl
    have e' := congrArg (ℓ w) e
    rw [map_sum] at e'
    exact e'.trans (Finset.sum_congr rfl fun i _ => value i p w)
  rw [Hv]
  obtain ⟨g,i,x,hx,rfl⟩ := N.cover p
  have term : ∀ i (k : Γ), 0 ≤ N.ext i (bump₁ W) (k⁻¹ • (g • N.c i x))*‖P.ρ k⁻¹ w‖^2 :=
    fun j k => mul_nonneg (N.ext_nonneg (fun _ => (bump₁ W).nonneg) _) (by positivity)
  have term' : ∀ j (k : Γ), 0 ≤ N.ext j (bump₁ W) (k⁻¹ • (g • N.c i x))*‖P.ρ k⁻¹ w‖^2 :=
    fun j k => mul_nonneg (N.ext_nonneg (fun _ => (bump₁ W).nonneg) _) (by positivity)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => finsum_nonneg (term' j))
    (Finset.mem_univ i))
  refine lt_of_lt_of_le ?_ (single_le_finsum g (fin i (g • N.c i x) w) (term' i))
  rw [inv_smul_smul,ext_at i _ (ball_subset_ball (by norm_num) hx)]
  have hpos := zero_lt_one.trans_le (N.one_le_local i hx)
  have : P.ρ g⁻¹ w ≠ 0 := fun z => w0 (by rw [← rep_inv' (ρ := P.ρ) g w,z,map_zero])
  have := norm_pos_iff.mpr this
  positivity

/-- Limits of solutions at a bounded distance. -/
theorem harmonic_of_bounded (Q : N.Force P) {M : N.sect P.twist} (hM : ∀ p, M.1 p ∈ Pos J) {t : ℕ → ℝ}
    (t0 : ∀ m, 0 < t m) (t1 : ∀ m, t m ≤ 1) (lim : Tendsto t atTop (𝓝 0)) {H : ℕ → N.sect P.twist}
    (sol : ∀ m, Q.Sol (t m) (H m)) {l : ℝ} (l0 : 0 ≤ l) (cl : ∀ m, Close M (H m) l) :
    ∃ (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J), tension H hH = 0 := by
  obtain ⟨F,F0,hF⟩ := Q.tense hM
  obtain ⟨c,C,G,c0,hs⟩ := within_slab hM F0.le l0
  have rg := slab_range Q c0 C G
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨v,wv,ev,-⟩ := rg.limit 𝒰 (fun m => ⟨(t0 m).le,t1 m⟩) (lim.mono_left at')
    (fun m => hs (H m) (hF (t m) (t0 m) (t1 m) (H m) (sol m)) (cl m)) fun m => (sol m).eq
  have pv := rg.mem wv
  refine ⟨v,pv,?_⟩
  have := (Force.sol_iff pv).mp (⟨pv,ev⟩ : Q.Sol 0 v)
  rwa [zero_smul] at this

/-- The two quotients with a fixed metric. -/
theorem exists_quotients [Nonempty N.ι] [Nontrivial E] {M H : N.sect P.twist}
    (hM : ∀ p, M.1 p ∈ Pos J) (hH : ∀ p, H.1 p ∈ Pos J) : ∃ a : ℝ,
      (∃ i, ∃ x ∈ closedBall (0 : W) 1, ∃ v : E, v ≠ 0 ∧
        ⟪op (H.1 (N.c i x)) v,v⟫ = Real.exp a*⟪op (M.1 (N.c i x)) v,v⟫) ∧
          ∀ p w, ⟪op (H.1 p) w,w⟫ ≤ Real.exp a*⟪op (M.1 p) w,w⟫ := by
  obtain ⟨μ,i,x,hx,v,v0,ev,le⟩ := top hM H
  have μ0 : 0 < μ := by
    have h := hH (N.c i x) v v0
    rw [ev] at h
    exact pos_of_mul_pos_left h (hM _ v v0).le
  refine ⟨Real.log μ,⟨i,x,hx,v,v0,?_⟩,?_⟩
  · rw [Real.exp_log μ0]; exact ev
  · rw [Real.exp_log μ0]; exact le

/-- A harmonic metric for an irreducible representation. -/
theorem exists_harmonic (R : N.Resolvent P.twist) [Nonempty N.ι] [Nontrivial E] (hN : N.Linked)
    (irr : P.Irred) (iso : ∀ v w, ⟪J v,J w⟫ = ⟪v,w⟫) (no : N.NoPos P) (no' : N.NoPos P.flip) :
    ∃ (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J), tension H hH = 0 := by
  obtain ⟨M,hM⟩ := exists_start N P
  obtain ⟨Q,h₁⟩ := exists_force hM
  let t : ℕ → ℝ := fun m => 1/((m : ℝ)+1)
  have t0 : ∀ m, 0 < t m := fun m => by positivity
  have t1 : ∀ m, t m ≤ 1 := fun m => (div_le_one (by positivity)).mpr (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose H sol using fun m => Q.continuity R h₁ (t0 m) (t1 m)
  have hM' := invS_pos hM
  choose a ha la using fun m => exists_quotients hM (sol m).pos
  choose b hb lb using fun m => exists_quotients hM' (invS_pos (sol m).pos)
  have lb' : ∀ m p w, ⟪op (M.1 p) w,w⟫ ≤ Real.exp (b m)*⟪op ((H m).1 p) w,w⟫ := fun m p w => by
    have := Form.inv_le (Pos.inv_mem ((sol m).pos p)) (Pos.inv_mem (hM p)) (Real.exp_pos (b m))
      (fun w => lb m p w) w
    rwa [Pos.inv_inv ((sol m).pos p),Pos.inv_inv (hM p)] at this
  have la' : ∀ m p w, ⟪op ((invS M hM).1 p) w,w⟫ ≤
      Real.exp (a m)*⟪op ((invS (H m) (sol m).pos).1 p) w,w⟫ := fun m p w =>
    Form.inv_le ((sol m).pos p) (hM p) (Real.exp_pos (a m)) (fun w => la m p w) w
  -- a bounded subsequence
  by_cases bdd : ∃ L, ∃ᶠ m in atTop, max (a m) (b m) ≤ L
  · obtain ⟨L,hL⟩ := bdd
    obtain ⟨φ,mφ,hφ⟩ := extraction_of_frequently_atTop hL
    refine harmonic_of_bounded Q hM (fun m => t0 (φ m)) (fun m => t1 (φ m))
      (lim.comp mφ.tendsto_atTop) (fun m => sol (φ m)) (l := max L 0) (le_max_right _ _) fun m p w => ?_
    have e₁ : Real.exp (a (φ m)) ≤ Real.exp (max L 0) := Real.exp_le_exp.mpr
      (((le_max_left _ _).trans (hφ m)).trans (le_max_left _ _))
    have e₂ : Real.exp (b (φ m)) ≤ Real.exp (max L 0) := Real.exp_le_exp.mpr
      (((le_max_right _ _).trans (hφ m)).trans (le_max_left _ _))
    exact ⟨(la _ p w).trans (mul_le_mul_of_nonneg_right e₁ (Pos.nonneg (hM p) w)),
      (lb' _ p w).trans (mul_le_mul_of_nonneg_right e₂ (Pos.nonneg ((sol _).pos p) w))⟩
  -- the unbounded case
  exfalso
  push Not at bdd
  have big : ∀ L, ∀ᶠ m in atTop, L < max (a m) (b m) := fun L => (bdd L).mono fun m hm => hm
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have split : (∃ᶠ m in atTop, b m ≤ a m ∧ 1 < max (a m) (b m)) ∨
      ∃ᶠ m in atTop, a m ≤ b m ∧ 1 < max (a m) (b m) := by
    rw [← frequently_or_distrib]
    exact ((big 1).mono fun m hm => (le_total (b m) (a m)).imp (fun h => ⟨h,hm⟩)
      fun h => ⟨h,hm⟩).frequently
  have toTop : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun m => max (a (φ m)) (b (φ m))) 𝒰 atTop :=
    fun φ mφ => tendsto_atTop.mpr fun L => at' ((mφ.tendsto_atTop.eventually (big L)).mono
      fun m hm => hm.le)
  rcases split with s | s
  · obtain ⟨φ,mφ,hφ⟩ := extraction_of_frequently_atTop s
    obtain ⟨F,F0,hF⟩ := Q.tense hM
    have e : ∀ m, max (a (φ m)) (b (φ m)) = a (φ m) := fun m => max_eq_left (hφ m).1
    let B : Blow 𝒰 M :=
      { H := fun m => H (φ m), l := fun m => a (φ m), F := F, hM := hM, F0 := F0.le
        tense := fun m => hF _ (t0 _) (t1 _) _ (sol _)
        close := fun m p w => ⟨la _ p w,(lb' _ p w).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (hφ m).1) (Pos.nonneg ((sol _).pos p) w))⟩
        one := fun m => by have := (hφ m).2; rw [e] at this; exact this.le
        inf := (toTop φ mφ).congr e }
    exact B.absurd hN irr iso no Q (fun m => t0 (φ m)) (fun m => sol (φ m)) fun m => ha (φ m)
  · obtain ⟨φ,mφ,hφ⟩ := extraction_of_frequently_atTop s
    obtain ⟨F,F0,hF⟩ := Q.flip.tense hM'
    have e : ∀ m, max (a (φ m)) (b (φ m)) = b (φ m) := fun m => max_eq_right (hφ m).1
    let B : Blow 𝒰 (invS M hM) :=
      { H := fun m => invS (H (φ m)) (sol _).pos, l := fun m => b (φ m), F := F, hM := hM'
        F0 := F0.le
        tense := fun m => hF _ (t0 _) (t1 _) _ (sol _).flip
        close := fun m p w => ⟨lb _ p w,(la' _ p w).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (hφ m).1) (Pos.nonneg (invS_pos (sol _).pos p) w))⟩
        one := fun m => by have := (hφ m).2; rw [e] at this; exact this.le
        inf := (toTop φ mφ).congr e }
    exact B.absurd hN (irr.flip iso) iso no' Q.flip (fun m => t0 (φ m)) (fun m => (sol (φ m)).flip)
      fun m => hb (φ m)

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
