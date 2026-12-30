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

public import LeanK6.TensorNorms.Filtrations.Bounds
public import LeanK6.TensorNorms.FusionNorms.Costs

@[expose] public section

/-!
# Bounds on the columns and the projection in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty


/-! # Tensor comparison on all original word pairs, with constants fixed once -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
    (M : Forgotten b hb Λ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    {P X Y U V W Z : Letter.{0} t (read b)}
local notation "K" => Local p
local notation "unit₀" => Letter.empty b hb (read_valid b hb)
local notation "prod₀" => Letter.tensor b hb (read_valid b hb)

local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))

open LeanK6.Flag.TensorSlots.Regular.FusCover
attribute [local instance] tpFinite

def alpha (u : Form b hb Λ U) : (U.V → K) → Value := M.gauge 𝒢 u ∘ column b hb Λ U

theorem norm_alpha (u : Form b hb Λ U) : IsNorm (ν p) (M.alpha u) :=
  (M.norm 𝒢 u).pullback _ (injective b hb Λ U)

theorem alpha_action (u : Form b hb Λ U) (v : Form b hb Λ V) (f : arrows U.R V.R) (z : U.V → K) :
    M.gauge u v f + M.alpha u z ≤ M.alpha v (f.val *ᵥ z) := by
  change M.gauge u v f + M.gauge 𝒢 u (column b hb Λ U z) ≤
    M.gauge 𝒢 v (column b hb Λ V (f.val *ᵥ z))
  refine (M.comp 𝒢 u v f (column b hb Λ U z)).trans_eq ?_
  exact congrArg (M.gauge 𝒢 v) (LeanK6.Flag.TensorSlots.Regular.FusCover.natural b hb Λ (R := U) (S := V) f z)

theorem Cost.alpha {M : Forgotten b hb Λ} {u : Form b hb Λ U} {v : Form b hb Λ V}
    {f : Matrix V.V U.V K} {c : ℝ} (h : M.Cost u v f (c : Value)) :
    LeanK6.Flag.Gain c (M.alpha u) (M.alpha v) f.mulVecLin := by
  obtain ⟨hf,hc⟩ := h
  exact fun x => (add_le_add hc le_rfl).trans (M.alpha_action u v ⟨f,hf⟩ x)

def firstCost : ℝ := -(M.gauge 𝒢 ((𝒢).tensor 𝒢) (diagonal b hb Λ)).untopD 0

variable (E : Regular.Pairings t (read b))

def secondCost : ℝ := -(M.gauge ((𝒢).tensor 𝒢) 𝒢 (contraction b hb Λ E)).untopD 0

theorem untop_bound (c : Value) : ((c.untopD 0 : ℝ) : Value) ≤ c := by
  induction c using WithTop.recTopCoe with
  | top => exact le_top
  | coe c => exact le_rfl

def columns (u : Form b hb Λ U) : Columns (ν p) (U.V → K) M.C where
  A := arrows (𝐆).R U.R
  X := arrows U.R (𝐆).R
  s := M.gauge 𝒢 u
  r := M.gauge u 𝒢
  e := E.e 𝐆 U
  norm := M.norm 𝒢 u
  gap := M.gap 𝒢 u (E.e 𝐆 U) (E.trace _ _)
  j := column b hb Λ U
  inj := injective b hb Λ U

def jointColumns (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Columns (ν p) ((U.V → K) ⊗[K] (V.V → K)) M.C where
  A := arrows (𝐆).R (prod₀ U V).R
  X := arrows (prod₀ U V).R (𝐆).R
  s := M.gauge 𝒢 (u.tensor v)
  r := M.gauge (u.tensor v) 𝒢
  e := E.e 𝐆 (prod₀ U V)
  norm := M.norm 𝒢 (u.tensor v)
  gap := M.gap 𝒢 (u.tensor v) (E.e 𝐆 (prod₀ U V)) (E.trace _ _)
  j := (column b hb Λ (prod₀ U V)).comp (Cross.coord K U.V V.V).toLinearMap
  inj := (injective b hb Λ _).comp (Cross.coord K U.V V.V).injective

def initial (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Initial (ν p) (U.V → K) (V.V → K) M.C M.C M.firstCost (M.secondCost E) where
  left := M.columns E u
  right := M.columns E v
  loss := M.C
  joint := M.jointColumns E u v
  M := rows b hb Λ E (R := U) (S := V)
  pure := by
    intro x y
    have hc := M.tensor 𝒢 u 𝒢 v (column b hb Λ U x) (column b hb Λ V y)
    let f := Regular.tensor b hb (read_valid b hb) (U := 𝐆) (V := U) (W := 𝐆) (Y := V)
      (column b hb Λ U x) (column b hb Λ V y)
    have hk := M.comp 𝒢 ((𝒢).tensor 𝒢) (u.tensor v) f (diagonal b hb Λ)
    have hj := congrArg (M.gauge 𝒢 (u.tensor v))
      (diagonal_column b hb Λ (R := U) (S := V) x y)
    rw [firstCost,neg_neg,add_comm]
    exact (add_le_add hc.symm.le (untop_bound _)).trans (hk.trans_eq hj)
  gain := by
    intro f g
    have ht := M.tensor u 𝒢 v 𝒢 f g
    let h := Regular.tensor b hb (read_valid b hb) (U := U) (V := 𝐆) (W := V) (Y := 𝐆) f g
    rw [secondCost,neg_neg]
    exact (add_le_add (untop_bound _) ht.symm.le).trans
      (M.comp (u.tensor v) ((𝒢).tensor 𝒢) 𝒢 (contraction b hb Λ E) h)
  identity := identity b hb Λ E (R := U) (S := V)

end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-!
# A uniformly bounded projection for each stable subspace of a word
-/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
open LeanK6.Flag.TensorSlots.Regular.Channels

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {n : ℕ} {d : Fin n → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] (M : Forgotten b hb Λ)
    {U V W Z P X : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)

def lin (A B : Letter.{0} (matrixTable d) (read b)) :
    arrows A.R B.R →ₗ[K] ((A.V → K) →ₗ[K] (B.V → K)) :=
  (Matrix.toLin').toLinearMap.comp (arrows A.R B.R).subtype

omit [∀ j, NeZero (d j)] in
theorem lin_trace (U V : Letter.{0} (matrixTable d) (read b))
    (f : arrows V.R U.R) (a : arrows U.R V.R) :
    Matrix.trace (f.val * a.val) =
      LinearMap.trace K _ ((lin V U f).comp (lin U V a)) := by
  change Matrix.trace (f.val * a.val) =
    LinearMap.trace K _ (f.val.mulVecLin.comp a.val.mulVecLin)
  rw [← Matrix.mulVecLin_mul,LinearMap.trace_eq_matrix_trace K (Pi.basisFun K U.V)]
  exact congrArg Matrix.trace (Matrix.toMatrix'_mulVecLin _).symm

def functional (i : Fin n) : Dual K ((𝐆).V → K) :=
  Classical.choose (cover (𝐆).R i (LeanK6.Flag.TensorSlots.Regular.FusCover.ne_zero b hb Λ _))

def channel (u : Form b hb Λ U) (S : Submodule K (U.V → K)) (i : Fin n) :
    Channel (ν p) (M.C : WithTop ℝ) (M.gauge u u) (lin U U) where
  S := Fin (d i) → K
  G := (𝐆).V → K
  U := piece U.R S i
  V := arrows (𝐆).R U.R
  R := arrows U.R (𝐆).R
  q := Regular.Channels.row (𝐆).R i (functional (hb := hb) i)
  cover := Classical.choose_spec (cover (𝐆).R i (LeanK6.Flag.TensorSlots.Regular.FusCover.ne_zero b hb Λ _))
  col := column U.R S i
  colInj := col_inj U.R S i
  j := includeSimple U.R S i (𝐆).R (functional (hb := hb) i)
  eval := lin 𝐆 U
  row := lin U 𝐆
  prod := fun f a => Regular.comp (U := U) (V := 𝐆) (W := U) f a
  realizes := by
    intro z
    exact LinearMap.mulVecLin_toMatrix' ((column U.R S i z).comp (Regular.Channels.row (𝐆).R i (functional (hb := hb) i)))
  compose x y := Matrix.mulVecLin_mul x.val y.val
  act := act U.R i
  left := fun f x y => col_act U.R S i x y f
  right := fun f z y => commute U.R i (𝐆).R (functional (hb := hb) i) z f y
  pairing := arrows.tracePerfect (𝐆).R U.R
  pair := lin_trace 𝐆 U
  s := M.gauge 𝒢 u
  r := M.gauge u 𝒢
  norm := M.norm 𝒢 u
  gap := M.gap 𝒢 u _ (arrows.tracePerfect_apply _ _)
  cost := M.comp u 𝒢 u

theorem span_channels (u : Form b hb Λ U) (S : Submodule K (U.V → K)) (h : Supported U.R S) :
    S = ⨆ j, (M.channel u S j).carrier := by
  apply le_antisymm
  · intro x hx
    have hy := congrArg (fun m => m *ᵥ x) U.R.diag
    simp only [Matrix.sum_mulVec] at hy
    rw [← hy.trans (Matrix.one_mulVec x)]
    apply Submodule.sum_mem
    rintro ⟨i,a⟩ _
    apply (le_iSup (fun j => (M.channel u S j).carrier) i : (M.channel u S i).carrier ≤ _)
    let z : piece U.R S i := ⟨_,input U.R S i h x hx a⟩
    apply Submodule.subset_span
    refine ⟨z, Pi.single a 1,?_⟩
    change column U.R S i z (Pi.single a 1) = U.R.mat ⟨i,a,a⟩ *ᵥ x
    rw [Regular.Channels.single]
    change U.R.mat ⟨i,a,0⟩ *ᵥ (U.R.mat ⟨i,0,a⟩ *ᵥ x) = _
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun M => M *ᵥ x) ((U.R.same i a 0 0 a).trans (if_pos rfl))
  · apply iSup_le
    intro j
    apply Submodule.span_le.mpr
    rintro z ⟨x,v,rfl⟩
    exact col_supported U.R S j h x v

theorem projection (u : Form b hb Λ U) (S : Submodule K (U.V → K)) (h : Supported U.R S)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p)) :
    ∃ e : arrows U.R U.R, 0 ≤ (M.C : WithTop ℝ) + M.gauge u u e ∧
      (∀ x, e.val *ᵥ x ∈ S) ∧ (∀ x ∈ S, e.val *ᵥ x = x) := by
  obtain ⟨e,he,hu⟩ := bounded_projection (M.channel u S) (M.norm u u) balls full
    (fun i j hij x v => separate U.R S i j hij x v)
    (M.span_channels u S h)
  exact ⟨e,he,hu.lands,hu.fixes⟩

end LeanK6.Power.Half.Double.Fus.Forgotten

end
