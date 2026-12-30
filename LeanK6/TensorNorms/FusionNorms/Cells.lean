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

public import LeanK6.TensorNorms.FusionNorms.Central
public import LeanK6.TensorNorms.FusionNorms.Bound
public import LeanK6.TensorNorms.Orthogonality.OrthogonalProjection
public import LeanK6.TensorNorms.Orthogonality.OrthogonalDual

@[expose] public section

/-! # Orthonormal columns and composition-dual rows for a general K

For a word W and a simple object i of K, take an r-orthonormal basis u : i → W of Hom_K(i,W)
and the composition-dual rows p_u : W → i. Then ∑ u ∘ p_u = id_W and r^#(p_u) = ν(dim F(i)).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

section Rows
variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] (𝓚 : Homs b hb Λ)
    {U : Letter.{0} t (read b)} (u : Form b hb Λ U)
    {m : Sm → ℕ} (B : ∀ i, Basis (Fin (m i)) K (𝓚.hom (.atom i) u))

/-- The composition-dual rows of a basis of the columns. -/
theorem dual_rows : ∃ q : ∀ i, Fin (m i) → 𝓚.hom u (.atom i),
    (∀ i a c, (q i a).val * (B i c).val = if a = c then 1 else 0) ∧
    ∑ i, ∑ a, (B i a).val * (q i a).val = 1 := by
  obtain ⟨n,e,q,h⟩ := 𝓚.split u
  choose s hs using fun i (a : Fin (n i)) (c : Fin (m i)) =>
    𝓚.scalar i _ (𝓚.comp (q i a).property (B i c).property)
  refine ⟨fun i a => ∑ k, (B i).repr (e i k) a • q i k,fun i a c => ?_,?_⟩
  · have hc : B i c = ∑ k, s i k c • e i k := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [← Matrix.one_mul (B i c).val,← h]
      rw [Matrix.sum_mul,Finset.sum_eq_single i]
      · rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by
          rw [Matrix.mul_assoc,hs,Matrix.mul_smul,Matrix.mul_one]; rfl
      · intro j _ hj
        rw [Matrix.sum_mul]
        exact Finset.sum_eq_zero fun k _ => by
          rw [Matrix.mul_assoc,𝓚.distinct i j hj.symm _
            (𝓚.comp (q j k).property (B i c).property),Matrix.mul_zero]
      · simp
    have hr := congrArg ((B i).coord a) hc
    simp only [map_sum,map_smul,Basis.coord_apply,Basis.repr_self,smul_eq_mul,
      Finsupp.single_apply] at hr
    rw [Submodule.coe_sum,Matrix.sum_mul]
    calc
      _ = (∑ k, s i k c * (B i).repr (e i k) a) • (1 : Matrix (Λ i).V (Λ i).V K) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Submodule.coe_smul,Matrix.smul_mul,hs,smul_smul,mul_comm]
      _ = _ := by
        rw [← hr]
        by_cases hac : a = c
        · simp [hac]
        · simp [hac,Ne.symm hac]
  · rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Submodule.coe_sum,Submodule.coe_smul,Matrix.mul_sum,Matrix.mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← (B i).sum_repr (e i k)]
    rw [Submodule.coe_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [Submodule.coe_smul,Matrix.smul_mul]

end Rows

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    (Q : Central 𝓚 N) {U V W Z : Letter.{0} t (read b)}

def cols (u : Form b hb Λ U) (i : Sm) :
    Basis (Fin (finrank (Local p) (𝓚.hom (.atom i) u))) (Local p) (𝓚.hom (.atom i) u) :=
  ((Q.norm (.atom i) u).basis (local_balls p) (ν_surjective p)).choose

theorem cols_onb (u : Form b hb Λ U) (i : Sm) : IsONB (ν p) (Q.r (.atom i) u) (Q.cols u i) :=
  ((Q.norm (.atom i) u).basis (local_balls p) (ν_surjective p)).choose_spec

def rows (u : Form b hb Λ U) : ∀ i, Fin (finrank (Local p) (𝓚.hom (.atom i) u)) →
    𝓚.hom u (.atom i) := (dual_rows 𝓚 u (Q.cols u)).choose

abbrev Cell (_ : Central 𝓚 N) (u : Form b hb Λ U) := Σ i : Sm, Fin (finrank (Local p) (𝓚.hom (.atom i) u))

abbrev ci (u : Form b hb Λ U) (a : Q.Cell u) : Matrix U.V (Λ a.1).V (Local p) :=
  (Q.cols u a.1 a.2).val
abbrev pr (u : Form b hb Λ U) (a : Q.Cell u) : Matrix (Λ a.1).V U.V (Local p) :=
  (Q.rows u a.1 a.2).val

theorem sum_cells (u : Form b hb Λ U) : ∑ i, Q.ci u i * Q.pr u i = 1 := by
  rw [Fintype.sum_sigma]
  exact (dual_rows 𝓚 u (Q.cols u)).choose_spec.2

theorem same_cell (u : Form b hb Λ U) (i : Q.Cell u) : Q.pr u i * Q.ci u i = 1 := by
  exact ((dual_rows 𝓚 u (Q.cols u)).choose_spec.1 i.1 i.2 i.2).trans (ite_eq_left rfl)

theorem col_mem (u : Form b hb Λ U) (a : Q.Cell u) : Q.ci u a ∈ 𝓚.hom (.atom a.1) u :=
  (Q.cols u a.1 a.2).property

theorem row_mem (u : Form b hb Λ U) (a : Q.Cell u) : Q.pr u a ∈ 𝓚.hom u (.atom a.1) :=
  (Q.rows u a.1 a.2).property

theorem other_cell (u : Form b hb Λ U) {i j : Q.Cell u} (h : i ≠ j) :
    Q.pr u i * Q.ci u j = 0 := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,c⟩ := j
  by_cases h' : i = j
  · subst j
    exact ((dual_rows 𝓚 u (Q.cols u)).choose_spec.1 i a c).trans
      (ite_eq_right fun e => h (by rw [e]))
  · exact 𝓚.distinct j i (Ne.symm h') _ (𝓚.comp (Q.row_mem u ⟨i,a⟩) (Q.col_mem u ⟨j,c⟩))

theorem col_value (u : Form b hb Λ U) (a : Q.Cell u) :
    Q.r (.atom a.1) u ⟨_,Q.col_mem u a⟩ = 0 := (Q.cols_onb u a.1).unit a.2

/-- The trace pairing between the columns and the rows. -/
def pairing (_ : Central 𝓚 N) (u : Form b hb Λ U) (i : Sm) :
    𝓚.hom u (.atom i) →ₗ[Local p] Dual (Local p) (𝓚.hom (.atom i) u) :=
  LinearMap.mk₂ (Local p) (fun f g => Matrix.trace (f.val * g.val))
    (fun f f' g => (congrArg Matrix.trace (Matrix.add_mul f.val f'.val g.val)).trans
      (Matrix.trace_add _ _))
    (fun c f g => (congrArg Matrix.trace (Matrix.smul_mul c f.val g.val)).trans
      (Matrix.trace_smul _ _))
    (fun f g g' => (congrArg Matrix.trace (Matrix.mul_add f.val g.val g'.val)).trans
      (Matrix.trace_add _ _))
    (fun c f g => (congrArg Matrix.trace (Matrix.mul_smul f.val c g.val)).trans
      (Matrix.trace_smul _ _))

theorem pairing_row (u : Form b hb Λ U) (i : Sm) (a c) :
    Q.pairing u i (Q.rows u i a) (Q.cols u i c) =
      if a = c then (Fintype.card (Λ i).V : Local p) else 0 := by
  have h := (dual_rows 𝓚 u (Q.cols u)).choose_spec.1 i a c
  change Matrix.trace ((Q.rows u i a).val * (Q.cols u i c).val) = _
  rw [show (Q.rows u i a).val * (Q.cols u i c).val = _ from h]
  split
  · exact Matrix.trace_one
  · exact Matrix.trace_zero _ _

include 𝓚 in
theorem card_ne (i : Sm) : (Fintype.card (Λ i).V : Local p) ≠ 0 :=
  have := 𝓚.nonempty i
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem pairing_bijective (u : Form b hb Λ U) (i : Sm) :
    Function.Bijective (Q.pairing u i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun f hf => ?_
    apply Subtype.ext
    change f.val = 0
    refine ((Matrix.mul_one f.val).symm.trans (congrArg (f.val * ·) (Q.sum_cells u).symm)).trans ?_
    refine (Matrix.mul_sum _ _ _).trans ?_
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Matrix.mul_assoc]
    suffices f.val * Q.ci u a = 0 by rw [this,Matrix.zero_mul]
    obtain ⟨j,a⟩ := a
    by_cases h : j = i
    · subst j
      obtain ⟨c,hc⟩ := 𝓚.scalar i _ (𝓚.comp f.property (Q.col_mem u ⟨i,a⟩))
      have ht : Matrix.trace (f.val * Q.ci u ⟨i,a⟩) = 0 := LinearMap.congr_fun hf (Q.cols u i a)
      rw [hc,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at ht
      rw [hc,(mul_eq_zero.mp ht).resolve_right (card_ne (𝓚 := 𝓚) i),zero_smul]
    · exact 𝓚.distinct j i h _ (𝓚.comp f.property (Q.col_mem u ⟨j,a⟩))
  · intro l
    refine ⟨∑ a, (l (Q.cols u i a) / (Fintype.card (Λ i).V : Local p)) • Q.rows u i a,?_⟩
    apply (Q.cols u i).ext
    intro c
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Q.pairing_row,
      smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact div_mul_cancel₀ _ (card_ne (𝓚 := 𝓚) i)

theorem row_sharp (u : Form b hb Λ U) (i : Sm) (a) :
    Orthogonal.dual (ν p) (Q.r (.atom i) u) (Q.pairing u i (Q.rows u i a)) =
      ν p (Fintype.card (Λ i).V : Local p) := by
  have e : Q.pairing u i (Q.rows u i a) =
      (Fintype.card (Λ i).V : Local p) • (Q.cols u i).dualBasis a := by
    apply (Q.cols u i).ext
    intro c
    rw [Q.pairing_row,LinearMap.smul_apply,smul_eq_mul,Basis.dualBasis_apply]
    split <;> simp_all
  have h := (Q.cols_onb u i).dualBasis
  rw [e,h.norm.smul,h.unit,add_zero]

theorem row_value (u : Form b hb Λ U) (a : Q.Cell u) :
    ν p (Fintype.card (Λ a.1).V : Local p) ≤ ν p ((N : Local p)^2) +
      Q.r u (.atom a.1) ⟨_,Q.row_mem u a⟩ := by
  obtain ⟨i,a⟩ := a
  let e := LinearEquiv.ofBijective _ (Q.pairing_bijective u i)
  have h := (Q.gap (.atom i) u e (fun _ _ => rfl)).upper (Q.rows u i a)
  exact (Q.row_sharp u i a).symm.le.trans h

end Central
end LeanK6.Power.Half.Double.Fus
