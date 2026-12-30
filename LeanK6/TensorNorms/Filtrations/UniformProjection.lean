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

public import LeanK6.TensorNorms.Filtrations.Maps
public import LeanK6.TensorNorms.Filtrations.PairingGap
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Uniform projections from test-word trace pairings

For a simple representation S the admissible columns are x q for a fixed cover q from
a test word G to S. The rows are dual for the pairing of admissible maps between G and
W. The action and trace identities give idempotence and the norm estimate.
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal Module

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {S W E : Type} [AddCommGroup S] [Module K S] [FiniteDimensional K S]
variable [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
variable {a : E → WithTop ℝ} {op : E →ₗ[K] (W →ₗ[K] W)} {γ : WithTop ℝ}

/-- A Schur test using only rank-one operators on a simple factor. -/
theorem scalar_trace [Nontrivial S] (f : S →ₗ[K] S)
    (h : ∀ (a : S →ₗ[K] S) x, f (a x) = a (f x)) (x : S) :
    (finrank K S : K) • f x = LinearMap.trace K S f • x := by
  let b := Module.finBasis K S
  let j : Fin (finrank K S) := ⟨0,Module.finrank_pos⟩
  let c := b.dualBasis j (f (b j))
  have hc (y : S) : f y = c • y := by
    have he := h ((b.dualBasis j).smulRight y) (b j)
    rw [LinearMap.smulRight_apply,Basis.dualBasis_apply_self,ite_eq_left rfl,one_smul,
      LinearMap.smulRight_apply] at he
    exact he
  have ht : LinearMap.trace K S f = c * (finrank K S : K) := by
    have e : f = c • LinearMap.id := LinearMap.ext hc
    rw [e,map_smul,LinearMap.trace_id,smul_eq_mul]
  rw [ht,hc,smul_smul,mul_comm]

theorem nat_nonneg (w : AddValuation K (WithTop ℝ)) (n : ℕ) : 0 ≤ w (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero,w.map_zero]; exact le_top
  | succ n h =>
    rw [Nat.cast_succ]
    exact (le_min h (le_of_eq w.map_one.symm)).trans (w.map_add _ _)

/-- A single simple label. E contains the available endomorphisms
of W. V and R are the two spaces of maps between G and W. U is the
multiplicity space of the desired subobject at S. -/
structure Channel (w : AddValuation K (WithTop ℝ)) (γ : WithTop ℝ)
    (a : E → WithTop ℝ) (op : E →ₗ[K] (W →ₗ[K] W)) where
  S : Type
  [addS : AddCommGroup S]
  [mulS : Module K S]
  [finS : FiniteDimensional K S]
  [neS : Nontrivial S]
  G : Type
  [addG : AddCommGroup G]
  [mulG : Module K G]
  [finG : FiniteDimensional K G]
  U : Type
  [addU : AddCommGroup U]
  [mulU : Module K U]
  [finU : FiniteDimensional K U]
  V : Type
  [addV : AddCommGroup V]
  [mulV : Module K V]
  [finV : FiniteDimensional K V]
  R : Type
  [addR : AddCommGroup R]
  [mulR : Module K R]
  q : G →ₗ[K] S
  cover : Function.Surjective q
  col : U →ₗ[K] (S →ₗ[K] W)
  colInj : Function.Injective col
  j : U →ₗ[K] V
  eval : V →ₗ[K] (G →ₗ[K] W)
  row : R →ₗ[K] (W →ₗ[K] G)
  prod : V → R → E
  realizes : ∀ x, eval (j x) = (col x).comp q
  compose : ∀ x y, op (prod x y) = (eval x).comp (row y)
  act : (S →ₗ[K] S) → W →ₗ[K] W
  left : ∀ f x y, act f (col x y) = col x (f y)
  right : ∀ f z y, q (row z (act f y)) = f (q (row z y))
  pairing : R ≃ₗ[K] Dual K V
  pair : ∀ y x, pairing y x = LinearMap.trace K G ((row y).comp (eval x))
  s : V → WithTop ℝ
  r : R → WithTop ℝ
  norm : IsNorm w s
  gap : PairingGap w s r pairing γ
  cost : ∀ x y, s x + r y ≤ a (prod x y)

attribute [instance] Channel.addS Channel.mulS Channel.finS Channel.neS
  Channel.addG Channel.mulG Channel.finG Channel.addU Channel.mulU Channel.finU
  Channel.addV Channel.mulV Channel.finV Channel.addR Channel.mulR

namespace Channel
variable (T : Channel w γ a op)

theorem inj : Function.Injective T.j := by
  intro x y h
  apply T.colInj
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := T.cover z
  have he := congrArg T.eval h
  rw [T.realizes,T.realizes] at he
  exact LinearMap.congr_fun he v

theorem action (y : T.R) (x : T.U) (u : T.S) :
    (finrank K T.S : K) • T.q (T.row y (T.col x u)) =
      T.pairing y (T.j x) • u := by
  let f := (T.q.comp (T.row y)).comp (T.col x)
  have h (g : T.S →ₗ[K] T.S) (v : T.S) : f (g v) = g (f v) := by
    simp only [f,LinearMap.comp_apply,← T.left,T.right]
  rw [T.pair,T.realizes,← LinearMap.comp_assoc,LinearMap.trace_comp_comm',
    ← LinearMap.comp_assoc]
  exact scalar_trace f h u

def carrier : Submodule K W :=
  Submodule.span K {y | ∃ x u, T.col x u = y}

theorem in_carrier (x : T.U) (u : T.S) : T.col x u ∈ T.carrier :=
  Submodule.subset_span ⟨x,u,rfl⟩

theorem prod_at (x : T.U) (p : T.R) (y : W) :
    op (T.prod (T.j x) p) y = T.col x (T.q (T.row p y)) := by
  rw [T.compose,T.realizes]
  rfl

theorem atom (x : T.U) (p : T.R) (z : T.U) (u : T.S) :
    op ((finrank K T.S : K) • T.prod (T.j x) p) (T.col z u) =
      T.pairing p (T.j z) • T.col x u := by
  rw [map_smul,LinearMap.smul_apply,T.prod_at,← map_smul,T.action,map_smul]

/-- The local operator selects one sector and annihilates all vectors
on which the corresponding identity block acts by zero. -/
structure Selects (e : E) : Prop where
  lower : 0 ≤ γ + a e
  lands : ∀ y, op e y ∈ T.carrier
  fixes : ∀ x u, op e (T.col x u) = T.col x u
  zero : ∀ y, T.act LinearMap.id y = 0 → op e y = 0

theorem choose (ha : IsNorm w a) (balls : ScalarBalls w) (full : Function.Surjective w) :
    ∃ e : E, T.Selects e := by
  obtain ⟨b,hb⟩ := (T.norm.pullback T.j T.inj).basis balls full
  obtain ⟨p,hp,hc⟩ := T.gap.orthonormal_rows T.norm balls full T.j T.inj hb
  let d : K := finrank K T.S
  let t := fun i => d • T.prod (T.j (b i)) (p i)
  let e := ∑ i, t i
  have fixed (j : Fin (finrank K T.U)) (u : T.S) :
      op e (T.col (b j) u) = T.col (b j) u := by
    simp only [e,t,d,map_sum,LinearMap.sum_apply,T.atom,hp,ite_smul,one_smul,zero_smul]
    simp
  refine ⟨e,?_,?_,?_,?_⟩
  · exact ha.row_sum T.prod T.cost Finset.univ (fun i => T.j (b i)) p (fun _ => d)
      (fun i _ => (hb.unit i).ge) (fun i _ => (hc i).2) (fun _ _ => nat_nonneg w _)
  · intro y
    rw [show e = ∑ i, t i from rfl,map_sum,LinearMap.sum_apply]
    apply T.carrier.sum_mem
    intro i _
    rw [show t i = d • T.prod (T.j (b i)) (p i) from rfl,
      map_smul,LinearMap.smul_apply,T.prod_at]
    exact T.carrier.smul_mem _ (T.in_carrier _ _)
  · intro x u
    rw [← b.sum_repr x]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,fixed]
  · intro y hy
    have hz (z : T.R) : T.q (T.row z y) = 0 := by
      have h := T.right LinearMap.id z y
      rw [hy,map_zero,map_zero,LinearMap.id_apply] at h
      exact h.symm
    simp only [e,t,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,T.prod_at,
      hz,map_zero,smul_zero,Finset.sum_const_zero]

end Channel

/-- Projection in the vector space W with prescribed range. It lies in the designated
space of permitted operators. -/
structure Targets (op : E →ₗ[K] (W →ₗ[K] W)) (U : Submodule K W) (e : E) : Prop where
  lands : ∀ x, op e x ∈ U
  fixes : ∀ x ∈ U, op e x = x

theorem Targets.idem {U : Submodule K W} {e : E} (h : Targets op U e) :
    (op e).comp (op e) = op e :=
  LinearMap.ext fun x => h.fixes _ (h.lands x)

theorem Targets.range {U : Submodule K W} {e : E} (h : Targets op U e) :
    LinearMap.range (op e) = U := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact h.lands _
  · exact fun hx => ⟨x,h.fixes _ hx⟩

/-- The cost is uniform in the multiplicities and in the number of simple labels. The
condition `spans` concerns the representation. -/
theorem bounded_projection {ι : Type} [Fintype ι] (T : ι → Channel w γ a op)
    (ha : IsNorm w a) (balls : ScalarBalls w) (full : Function.Surjective w)
    (separate : ∀ i j, i ≠ j → ∀ x u,
      (T i).act LinearMap.id ((T j).col x u) = 0)
    {U : Submodule K W} (spans : U = ⨆ j, (T j).carrier) :
    ∃ e : E, 0 ≤ γ + a e ∧ Targets op U e := by
  classical
  choose e he using fun i => (T i).choose ha balls full
  let p := ∑ i, e i
  have fixes (j : ι) (x : (T j).U) (z : (T j).S) :
      op p ((T j).col x z) = (T j).col x z := by
    dsimp only [p]
    rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single j]
    · exact (he j).fixes _ _
    · exact fun i _ hij => (he i).zero _ (separate i j hij x z)
    · exact fun h => (h (Finset.mem_univ _)).elim
  refine ⟨p,ha.sum_shift (fun i _ => (he i).lower),?_,?_⟩
  · intro y
    dsimp only [p]
    rw [map_sum,LinearMap.sum_apply,spans]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => (T j).carrier) i : (T i).carrier ≤ _) ((he i).lands y)
  · have h : U ≤ LinearMap.ker (op p - LinearMap.id) := by
      rw [spans]
      apply iSup_le
      intro j
      apply Submodule.span_le.mpr
      rintro y ⟨x,z,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply,LinearMap.id_apply,fixes,sub_self]
    intro x hx
    have hz := LinearMap.mem_ker.mp (h hx)
    rwa [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero] at hz

/-- From the endomorphism lower bound to a pointwise gain on the
underlying word norm. -/
theorem bounded_gain {c : ℝ} {e : E} {α : W → WithTop ℝ}
    (he : 0 ≤ (c : WithTop ℝ) + a e)
    (apply : ∀ e x, a e + α x ≤ α (op e x)) : Gain (-c) α α (op e) := by
  have h := add_le_add_right he ((-c : ℝ) : WithTop ℝ)
  rw [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,
    zero_add] at h
  exact gain_of_composition _ h (apply e)

end LeanK6.Flag
