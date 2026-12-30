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

public import LeanK6.InvariantTensors.Contractions.Dual

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

namespace LeanK6.Divisibility.TensorContractions
open LeanK6.IntegralTensors LeanK6.Ribbon LeanK6.GroundField LeanK6.RegularTrace
open LeanK6.TraceBounds.AntipodeTrace LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix LinkedPair
open scoped Kronecker TensorProduct

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[K] SplitAlg K d)

local notation "S" => HopfAlgebra.antipode K (A := J)
local notation "ε" => Coalgebra.counit (R := K) (A := J)

variable (T : Crossing K J)

/-- The convolution of matrix characters is the character of the tensor product. -/
theorem tensor_character {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : J →ₐ[K] Matrix X X K) (Q : J →ₐ[K] Matrix Y Y K) {f g : Dual K J}
    (hf : ∀ x, f x = Matrix.trace (P x)) (hg : ∀ x, g x = Matrix.trace (Q x)) (x : J) :
    conv f g x = Matrix.trace (Rep.pair P Q x) := by
  rw [conv_apply, Rep.pair_apply _ _ (Coalgebra.Repr.arbitrary K x), Matrix.trace_sum]
  simp only [hf,hg,Matrix.trace_kronecker]

theorem cyclic_character (i : Fin n) (x y : J) :
    character e i (x*y) = character e i (y*x) := by
  simp only [character_apply,map_mul,Pi.mul_apply]
  exact Matrix.trace_mul_comm _ _

theorem cyclic_tensor (i j : Fin n) (x y : J) :
    conv (character e i) (character e j) (x*y) = conv (character e i) (character e j) (y*x) := by
  simp only [tensor_character (component e i) (component e j) (character_apply e i)
    (character_apply e j), map_mul]
  exact Matrix.trace_mul_comm _ _

/-- Symmetry of the Hopf link using R₂₁R and the two cyclic functionals. -/
theorem drinfeld_symmetric (f g : Dual K J)
    (hf : ∀ x y, f (x*y) = f (y*x)) (hg : ∀ x y, g (x*y) = g (y*x)) :
    g (T.drinfeld f) = f (T.drinfeld g) := by
  simp only [T.drinfeld_apply,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, hf (T.r j), hg (T.l j)]

theorem link_symmetric (i j : Fin n) : link e T i j = link e T j i :=
  drinfeld_symmetric T _ _ (cyclic_character e i) (cyclic_character e j)

variable [∀ i, NeZero (d i)]

/-- The unit multiplicity of X*Y will be the dimension of this Hom. -/
theorem schur_rank (i j : Fin n) :
    finrank K (Rep.Maps (component e j) (component e i)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    let u : Rep.Maps (component e i) (component e i) := ⟨1,Rep.identity _⟩
    have hn : u ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
    rw [ite_eq_left rfl]
    apply (finrank_eq_one_iff_of_ne_zero' u hn).mpr
    intro w
    obtain ⟨c,hc⟩ := scalar_end e i w.val w.property
    exact ⟨c,Subtype.ext hc.symm⟩
  rw [ite_eq_right h, Submodule.finrank_eq_zero]
  apply bot_unique
  intro x hx
  have he : component e i (LinkedPair.central e i) * x = x * component e j (LinkedPair.central e i) :=
    hx (LinkedPair.central e i)
  rw [central_at,ite_eq_left rfl,central_at,ite_eq_right h,Matrix.one_mul,Matrix.mul_zero] at he
  exact he

/-- The normalized integral is the unit-isotypic projector.  Its trace
on a cable is computed by summing over the whole Hom and its dual. -/
theorem cable_trace (L : Integral K J) (hs : Function.Involutive S) (i j : Fin n) :
    Matrix.trace (Rep.cable (component e j) (component e i) L.e) =
      if i = j then 1 else 0 := by
  let β := Module.finBasis K (Rep.Maps (component e j) (component e i))
  rw [← Rep.columns_rows _ _ L hs β, Matrix.trace_mul_comm, Rep.rows_columns,
    Matrix.trace_one,Fintype.card_fin,schur_rank]
  split <;> simp

/-- The pair character at the normalized integral detects the dual label.
The isomorphism to the chosen representative is only used inside a trace. -/
theorem orthogonality (L : Integral K J) (hs : Function.Involutive S) (i j k : Fin n)
    (hjk : component e j (S (LinkedPair.central e k)) ≠ 0) :
    conv (character e j) (character e i) L.e = if i = k then 1 else 0 := by
  obtain ⟨q⟩ := dual_representative e hs j k hjk
  have hd (x : J) : character e j x = Matrix.trace (Rep.dual (component e k) x) := by
    rw [Rep.dual_apply,Matrix.trace_transpose]
    change _ = character e k (S x)
    rw [q.dual_character,hs]
  rw [tensor_character (Rep.dual (component e k)) (component e i) hd (character_apply e i)]
  exact cable_trace e L hs i k

variable [CharZero K]

/-- Replacing one link operator by its scalar on the k-th simple gives
the k-th summand of the regular character. -/
theorem link_product (hs : Function.Involutive S) (i j k : Fin n) :
    link e T i k * link e T k j =
      (d k : K) * character e k (T.drinfeld (character e j) * T.drinfeld (character e i)) := by
  rw [link_symmetric e T k j]
  change _ = (d k : K) * Matrix.trace (component e k _)
  rw [map_mul, is_scalar e T hs j k, Matrix.smul_mul, Matrix.one_mul,Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (d k)))]
  rw [mul_comm]
  rfl

theorem square_regular (hs : Function.Involutive S) (i j : Fin n) :
    (link e T ^ 2) i j = conv (character e j) (character e i) (T.drinfeld (reg K J)) := by
  rw [drinfeld_symmetric T _ _ (reg_comm K) (cyclic_tensor e j i),
    drinfeld_conv T hs _ _ (cyclic_character e j),
    pow_two, Matrix.mul_apply, regular_colors e]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, link_product e T hs]

variable [Module.Finite K J] {N : ℕ}

/-- Full unnormalized Hopf-link square, before taking row zero.  The
dual permutation is characterized using the central idempotents. -/
theorem link_square (hs : Function.Involutive S) (L : Integral K J)
    (hr : finrank K J = N ^ 2) (hf : Function.Surjective T.drinfeld)
    (τ : Equiv.Perm (Fin n))
    (hd : ∀ i j, τ i = j ↔ component e i (S (LinkedPair.central e j)) ≠ 0)
    (i j : Fin n) :
    (link e T ^ 2) i j = if i = τ j then (N : K)^2 else 0 := by
  rw [square_regular e T hs, regular_projector T L hs hf, hr, Nat.cast_pow, map_smul,
    smul_eq_mul,orthogonality e L hs i j (τ j) ((hd _ _).mp rfl)]
  split <;> simp

/-- The unit row of the Hopf-link square and the meridian eigenvalue Sᵢⱼ/dⱼ give the
projector formula. -/
theorem row (hs : Function.Involutive S) (L : Integral K J)
    (hr : finrank K J = N ^ 2) (hf : Function.Surjective T.drinfeld) :
    Nonempty (Row e T L N) := by
  obtain ⟨u,h1,hu⟩ := unit_block e (Bialgebra.counitAlgHom K J)
  change ∀ x, component e u x = ε x • 1 at hu
  have ha : Anti S := ⟨HopfAlgebra.antipode_one,antipode_product K,hs⟩
  obtain ⟨τ,hτ,hd⟩ := LinkedPair.duality e ha (Bialgebra.counitAlgHom K J)
    (fun x => HopfAlgebra.counit_antipode x) hu
  let D : ModularRow K N n :=
    ⟨link e T,u,τ,hτ,d,fun j => NeZero.ne _,h1,first_row e T hu h1,
      link_square e T hs L hr hf τ hd u⟩
  refine ⟨D,rfl,?_,is_scalar e T hs⟩
  intro j
  rw [block_integral e hu L]
  change _ = (if j = u then (1:K) else 0) • _
  split <;> simp

section Meridian

variable {X : Type} [Fintype X] [DecidableEq X] (P : J →ₐ[K] Matrix X X K)

/-- Take the partial trace of two crossings with no extra twist. -/
def loop {Y : Type} [Fintype Y] [DecidableEq Y] (A : J →ₐ[K] Matrix Y Y K) :
    Matrix X X K := Rep.closeL (Rep.crossing P A T * Rep.crossing A P T)

omit [CharZero K] [Module.Finite K J] [∀ i, NeZero (d i)] in
theorem loop_action {Y : Type} [Fintype Y] [DecidableEq Y]
    (A : J →ₐ[K] Matrix Y Y K) (f : Dual K J) (hf : ∀ x, f x = Matrix.trace (A x)) :
    loop T P A = P (T.drinfeld f) := by
  rw [loop,Rep.cross_square,← Crossing.monodromy,T.monodromy_sum,T.drinfeld_apply]
  ext x y
  simp only [Rep.closeL,Matrix.of_apply,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,
    Rep.external_apply,Matrix.kronecker_apply,hf,Matrix.trace,Matrix.diag_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

omit [Module.Finite K J] in
/-- The zero-framed meridian acts by Sᵢⱼ/dⱼ on every simple. -/
theorem meridian_scalar (hs : Function.Involutive S) (i j : Fin n) :
    loop T (component e j) (component e i) = (link e T i j / (d j : K)) • 1 := by
  rw [loop_action T _ _ (character e i) (character_apply e i),is_scalar e T hs]

omit [CharZero K] [Module.Finite K J] [∀ i, NeZero (d i)] in
/-- Reversing a meridian replaces its label by the dual. Passing to the chosen
representative preserves the closed-loop trace. -/
theorem reverse_loop (i j : Fin n) (w : DualWitness e i j) :
    loop T P (Rep.dual (component e i)) = loop T P (component e j) := by
  rw [loop_action T P _ (character e j),loop_action T P _ (character e j) (character_apply e j)]
  intro x
  rw [w.dual_character,Rep.dual_apply,Matrix.trace_transpose]
  rfl

omit [CharZero K] [Module.Finite K J] [∀ i, NeZero (d i)] in
/-- The displayed meridian equation, on any cable representation P. -/
theorem meridian_formula {L : Integral K J} (R : Row e T L N) (hN : (N : K) ≠ 0) :
    P L.e = ((N : K)^2)⁻¹ • ∑ i, (d i : K) • loop T P (component e i) := by
  have h := congrArg P (Row.expansion e T L R)
  simp only [map_sum,map_smul] at h
  simp_rw [fun i => loop_action T P (component e i) (character e i) (character_apply e i)]
  rw [← h, inv_smul_smul₀ (pow_ne_zero _ hN)]

omit [Module.Finite K J] in
theorem reverse_weighted (hs : Function.Involutive S) (τ : Equiv.Perm (Fin n))
    (hd : ∀ i j, τ i = j ↔ component e i (S (LinkedPair.central e j)) ≠ 0) :
    ∑ i, (d i : K) • loop T P (Rep.dual (component e i)) =
    ∑ i, (d i : K) • loop T P (component e i) := by
  rw [← Equiv.sum_comp τ (fun i => (d i : K) • loop T P (component e i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨w⟩ := dual_representative e hs i (τ i) ((hd _ _).mp rfl)
  rw [reverse_loop e T P i (τ i) w,congrArg (fun m : ℕ => (m : K)) w.dimension]

end Meridian
end LeanK6.Divisibility.TensorContractions
