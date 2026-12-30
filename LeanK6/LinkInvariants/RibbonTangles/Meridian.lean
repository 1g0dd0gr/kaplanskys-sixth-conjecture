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

public import LeanK6.LinkInvariants.RibbonTangles.LabelDual
public import LeanK6.InvariantTensors.Contractions.Meridian
public import LeanK6.ColoredSpheres.Meridians.RegularMeridian

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

/-! # Row zero of the Hopf-link square and the meridian projector (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.IntegralTensors


namespace LinkedPair
open LeanK6.GroundField LeanK6.RegularTrace LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian Module Matrix

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)
    (T : Crossing K J)

local notation "S" => HopfAlgebra.antipode K (A := J)
local notation "ε" => Coalgebra.counit (R := K) (A := J)

/-- An unnormalized Hopf link with the first color on the meridian. -/
def link : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => Matrix.trace (component e j (T.drinfeld (character e i)))

theorem drinfeld_unit : T.drinfeld ε = 1 := by
  have h : (∑ i, ε (T.r i) • T.l i) * ∑ j, ε (T.l j) • T.r j = 1 := by
    rw [T.counit_r,T.counit_l,mul_one]
  rw [Finset.sum_mul] at h
  simp only [Finset.mul_sum,smul_mul_assoc] at h
  simp only [mul_smul_comm,smul_smul] at h
  rw [T.drinfeld_apply]
  simpa only [Bialgebra.counit_mul] using h

variable {u : Fin n}

theorem unit_character (hu : ∀ x, component e u x = ε x • 1) (h1 : d u = 1) : character e u = ε := by
  ext x
  change Matrix.trace (component e u x) = _
  rw [hu,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,h1,Nat.cast_one,smul_eq_mul,mul_one]

theorem first_row (hu : ∀ x, component e u x = ε x • 1) (h1 : d u = 1) (i : Fin n) : link e T u i = (d i : K) := by
  change Matrix.trace (component e i (T.drinfeld (character e u))) = _
  rw [unit_character e hu h1,drinfeld_unit,map_one,Matrix.trace_one,Fintype.card_fin]

variable [∀ i, NeZero (d i)]

theorem block_integral (hu : ∀ x, component e u x = ε x • 1) (H : Integral K J) (i : Fin n) :
    component e i H.e = if i = u then 1 else 0 := by
  by_cases hi : i = u
  · subst i
    rw [hu,H.eps,one_smul,ite_eq_left rfl]
  have hz : ε (central e i) = 0 := by
    apply scalar_unique (d := d) (i := u)
    rw [← hu,central_at,ite_eq_right hi,zero_smul]
  have he := congrArg (component e i) (H.left (central e i))
  rw [map_mul,central_at,ite_eq_left rfl,one_mul,hz,zero_smul,map_zero] at he
  rw [ite_eq_right hi,he]

theorem is_scalar [CharZero K] (hs : Function.Involutive S) (i j : Fin n) :
    component e j (T.drinfeld (character e i)) =
      (link e T i j / (d j : K)) • 1 := by
  have hcyc (x y : J) : character e i (x*y) = character e i (y*x) := by
    simp only [character_apply,map_mul,Pi.mul_apply]
    exact Matrix.trace_mul_comm _ _
  obtain ⟨a,ha⟩ := on_simple e j (T.drinfeld (character e i))
    (fun x => (RegularMeridian.central T hs _ hcyc x).symm)
  have hn : (d j : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [link,Matrix.of_apply,ha,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,
    smul_eq_mul,mul_div_cancel_right₀ _ hn]

variable [CharZero K] [Module.Finite K J] {N : ℕ}

theorem square_row (hu : ∀ x, component e u x = ε x • 1) (h1 : d u = 1)
    (hs : Function.Involutive S) (H : Integral K J) (hr : finrank K J = N ^ 2) (hf : Function.Surjective T.drinfeld)
    (j : Fin n) :
    (link e T ^ 2) u j = if j = u then (N : K)^2 else 0 := by
  have he := congrArg (fun x => Matrix.trace (component e j x))
    (regular_projector T H hs hf)
  rw [regular_colors e,hr,Nat.cast_pow] at he
  simp only [map_sum,map_smul,Matrix.trace_sum,Matrix.trace_smul,
    smul_eq_mul,block_integral e hu H] at he
  rw [pow_two,Matrix.mul_apply]
  simp only [first_row e T hu h1]
  change (∑ i, (d i : K) * Matrix.trace (component e j (T.drinfeld (character e i)))) = _
  rw [he]
  by_cases hj : j = u
  · subst j
    simp [Matrix.trace_one,h1]
  simp [hj]

/-- The action of meridians on each simple object recovers the projector from row zero. -/
structure Row (H : Integral K J) (N : ℕ) where
  data : ModularRow K N n
  dim : data.dim = d
  integral : ∀ j, component e j H.e = data.projector j • 1
  meridian : ∀ i j, component e j (T.drinfeld (character e i)) =
      data.meridian i j • 1

theorem row (hs : Function.Involutive S) (H : Integral K J)
    (hr : finrank K J = N ^ 2) (hf : Function.Surjective T.drinfeld) :
    Nonempty (Row e T H N) := by
  obtain ⟨u,h1,hu⟩ := unit_block e (Bialgebra.counitAlgHom K J)
  change ∀ x, component e u x = ε x • 1 at hu
  have ha : Anti S := ⟨HopfAlgebra.antipode_one,antipode_product K,hs⟩
  obtain ⟨τ,hτ,_⟩ := duality e ha (Bialgebra.counitAlgHom K J)
    (fun x => HopfAlgebra.counit_antipode x) hu
  have hsq (j : Fin n) :
      (link e T ^ 2) u j = if u = τ j then (N : K)^2 else 0 := by
    have hiff : u = τ j ↔ j = u := by
      rw [← τ.injective.eq_iff (a := j) (b := u),hτ,eq_comm]
    simp only [square_row e T hu h1 hs H hr hf,hiff]
  let D : ModularRow K N n :=
    ⟨link e T,u,τ,hτ,d,fun j => NeZero.ne _,h1,first_row e T hu h1,hsq⟩
  refine ⟨D,rfl,?_,is_scalar e T hs⟩
  intro j
  rw [block_integral e hu H]
  change _ = (if j = u then (1:K) else 0) • _
  split <;> simp

omit [Module.Finite K J] [CharZero K] [∀ i, NeZero (d i)] in
theorem Row.expansion (H : Integral K J) (R : Row e T H N) :
    (N : K)^2 • H.e = ∑ i, (d i : K) • T.drinfeld (character e i) := by
  apply e.injective
  funext j
  change component e j ((N : K)^2 • H.e) =
    component e j (∑ i, (d i : K) • T.drinfeld (character e i))
  simp only [map_smul,map_sum,R.integral,R.meridian,smul_smul]
  rw [← Finset.sum_smul,R.data.project,R.dim]

end LinkedPair
end LeanK6.Ribbon
