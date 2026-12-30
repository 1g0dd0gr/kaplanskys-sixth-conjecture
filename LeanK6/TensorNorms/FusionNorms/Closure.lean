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

public import LeanK6.TensorNorms.Filtrations.Closure
public import LeanK6.TensorNorms.FusionNorms.Costs

@[expose] public section

/-!
# Compatibility of the trace and the contraction in K
-/


/-! # The ordinary trace contraction obtained from a single evaluation -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct

namespace Samples

variable {F D I J B : Type} [Field F] {n : ℕ} (e : J ≃ Fin n)
    [Fintype D] [DecidableEq D] [DecidableEq I] [Fintype I]

theorem apply_pair (M : I → Matrix D D F) (t : Fin n → Matrix D D F) :
    ((State.op M ⊗ₖ (1 : Matrix D D F)) *
      (perm F (Equiv.prodAssoc I D D).symm *
        ((1 : Matrix I I F) ⊗ₖ pair e t))) =
      Matrix.of (fun z a => (M a.1 * t (e a.2)) z.1 z.2) := by
  ext ⟨a,b⟩ ⟨x,y⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.kronecker_apply,Matrix.one_apply,Matrix.of_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,State.op,pair,perm,Equiv.prodAssoc_symm_apply]
  simp [Prod.mk.injEq]
  simp only [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_ite,mul_zero]

theorem close_eq (M : I → Matrix D D F) (t : Fin n → Matrix D D F) :
    Duality.cap F D * ((State.op M ⊗ₖ (1 : Matrix D D F)) *
      (perm F (Equiv.prodAssoc I D D).symm *
        ((1 : Matrix I I F) ⊗ₖ pair e t))) = joint e (close M t) := by
  rw [apply_pair e]
  ext _ ⟨x,y⟩
  simp [Duality.cap,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.one_apply,joint,close,Matrix.trace,Matrix.diag_apply]

omit [Fintype I] [DecidableEq I] in
theorem joint_eq [Fintype B] (L : I → Matrix B B F) (a : Fin n → F) :
    perm F (Equiv.punitProd Unit) *
      ((Matrix.of fun (_ : Unit) i => ptr L i) ⊗ₖ row e a) =
        joint e (fun x j => ptr L x * a j) := by
  ext _ ⟨x,y⟩
  simp [Matrix.mul_apply,perm,joint,row]

omit [Fintype I] [DecidableEq I] in
theorem unjoint_eq [Fintype B] (L : I → Matrix B B F) (a : Fin n → F) :
    perm F (Equiv.punitProd Unit).symm *
      joint e (fun x j => ptr L x * a j) =
      ((Matrix.of fun (_ : Unit) i => ptr L i) ⊗ₖ row e a) := by
  ext _ ⟨x,y⟩
  simp [Matrix.mul_apply,perm,joint,row]

end Samples
end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-!
# Contraction of an auxiliary probe in the Hom norm of §6.1
-/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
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

namespace Ribbon
variable {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    (R : M.Ribbon hs)
    (x : Form b hb Λ X) (u : Form b hb Λ P) (v : Form b hb Λ Y)
    {B : Type} [Fintype B] (A : X.V → Matrix P.V P.V (Local p)) (L : X.V → Matrix B B (Local p))
    (hA : State.good (X.R.tensor (read_valid b hb) P.R) P.R (State.op A))
    (hL : State.good X.R (Letter.empty b hb (read_valid b hb)).R (Matrix.of fun (_ : Unit) i => ptr L i))

include R hA in
theorem cap_lower (t₀ : Fin (Fintype.card Y.V) → Matrix P.V P.V K)
    (ht : Samples.pair (Fintype.equivFin Y.V) t₀ ∈
      arrows Y.R (prod₀ P (State.contra b hb hs P)).R) :
    M.gauge (x.tensor u) u ⟨State.op A,hA⟩ +
      M.rate v (u.tensor (u.dual hs)) (Samples.pair (Fintype.equivFin Y.V) t₀) ≤
    M.rate (x.tensor v) .unit (Samples.joint (Fintype.equivFin Y.V) (close A t₀)) := by
  have hf : M.Cost (x.tensor u) u (State.op A) (M.gauge (x.tensor u) u ⟨State.op A,hA⟩) :=
    ⟨hA,le_rfl⟩
  have ht' := Cost.exact_rate M v (u.tensor (u.dual hs)) ht
  have h := ((hf.right (R.ident (u.dual hs))).comp
    ((ht'.left (R.ident x)).post (R.assoc x u (u.dual hs)).2)).post (R.cap u)
  rw [← Samples.close_eq]
  exact h.bound

include R hL in
theorem row_exact (a : Fin (Fintype.card Y.V) → K)
    (ha : Samples.row (Fintype.equivFin Y.V) a ∈ arrows Y.R (unit₀).R) :
    M.rate (x.tensor v) .unit (Samples.joint (Fintype.equivFin Y.V) (fun i j => ptr L i * a j)) =
    M.gauge x .unit ⟨_,hL⟩ + M.rate v .unit (Samples.row (Fintype.equivFin Y.V) a) := by
  let f : Matrix Unit X.V K := Matrix.of fun _ i => ptr L i
  let g := Samples.row (Fintype.equivFin Y.V) a
  have hf : M.Cost x .unit f (M.gauge x .unit ⟨f,hL⟩) := ⟨hL,le_rfl⟩
  have h := (hf.tensor (Cost.exact_rate M v .unit ha)).post (R.lunit .unit).1
  have h : M.Cost (x.tensor v) .unit
      (Samples.joint (Fintype.equivFin Y.V) (fun i j => ptr L i * a j))
      (M.gauge x .unit ⟨f,hL⟩ + M.rate v .unit g) := by
    rw [← Samples.joint_eq]
    exact h
  apply le_antisymm _ h.bound
  have h' := (Cost.exact_rate M (x.tensor v) .unit h.choose).post (R.lunit .unit).2
  have hh : M.Cost (x.tensor v) (.tensor .unit .unit)
      ((Matrix.of fun (_ : Unit) i => ptr L i) ⊗ₖ (Samples.row (Fintype.equivFin Y.V) a))
      (M.rate (x.tensor v) .unit
        (Samples.joint (Fintype.equivFin Y.V) (fun i j => ptr L i * a j))) := by
    exact (congrArg (fun z => M.Cost (x.tensor v) (.tensor .unit .unit) z
      (M.rate (x.tensor v) .unit (Samples.joint (Fintype.equivFin Y.V) (fun i j => ptr L i * a j))))
      (Samples.unjoint_eq (Fintype.equivFin Y.V) L a)).mp h'
  obtain ⟨_,bound⟩ := hh
  rw [M.rate_of v .unit _ ha]
  exact bound.trans_eq (M.tensor x .unit v .unit ⟨f,hL⟩ ⟨g,ha⟩)

include R hA hL in
theorem compatible :
    Compatible (M.aux hs x u) A L (M.gauge (x.tensor u) u ⟨State.op A,hA⟩)
      (M.gauge x .unit ⟨_,hL⟩) where
  finite := by
    rintro ⟨_,⟨Y,v⟩,rfl⟩ a ha hne
    apply M.rate_ne v .unit (Samples.row (Fintype.equivFin Y.V) a) ha
    intro h
    apply hne
    funext j
    obtain ⟨i,rfl⟩ := (Fintype.equivFin Y.V).surjective j
    exact congrArg (fun z => z () i) h
  closeLower := by
    rintro ⟨_,⟨Y,v⟩,rfl⟩ t₀ ht
    exact R.cap_lower x u v A hA t₀ ht
  tensorExact := by
    rintro ⟨_,⟨Y,v⟩,rfl⟩ a ha
    exact R.row_exact x v L hL a ha

end Ribbon
end LeanK6.Power.Half.Double.Fus.Forgotten

end
