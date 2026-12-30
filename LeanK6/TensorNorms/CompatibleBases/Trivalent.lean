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

public import LeanK6.TensorNorms.SimpleObjects.Gauge
public import LeanK6.TensorNorms.CompatibleBases.Arrow
public import LeanK6.TensorNorms.CompatibleBases.Finite
public import Mathlib.LinearAlgebra.Basis.SMul

/-! # The finite trace gap for the projection dual to a trivalent inclusion -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Orthogonal
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

def reindex (a c d : S) :
    Fin (T.n (a,c,d)) ≃ T.Idx (.atom d) (.tensor (.atom a) (.atom c)) :=
  finCongr ((T.decomp a c).mult_col T.family d)

def weight (z : S → ℕ → kˣ) (a c d : S) (n : ℕ) := z a n * z c n / z d n

def selected (n : ℕ) : T.Tris := fun a c d =>
  ((T.basis (G n) (.atom d) (.tensor (.atom a) (.atom c))).reindex
    (T.reindex a c d).symm).unitsSMul (fun _ => weight z a c d n)

abbrev tri (n : ℕ) := T.inBasis (T.selected G z n)

abbrev product (a c : S) : W S := .tensor (.atom a) (.atom c)

theorem selected_u (a c d : S) (i : Fin (T.n (a,c,d))) (n : ℕ) :
    (T.tri G z n).u a c d i = (weight z a c d n : k) •
      (T.basis (G n) (.atom d) (product a c) (T.reindex a c d i)).val := by
  rw [tri,T.inBasis_u]
  let B := T.basis (G n) (.atom d) (product a c)
  let e := T.reindex a c d
  have he := Basis.unitsSMul_apply (v := B.reindex e.symm) (w := fun _ => weight z a c d n) i
  rw [Basis.reindex_apply] at he
  exact congrArg Subtype.val he

theorem bounded_u (a c d : S) (i : Fin (T.n (a,c,d))) :
    T.Bound G (.atom d) (product a c)
      (fun n => (↑((weight z a c d n)⁻¹) : k) • (T.tri G z n).u a c d i) := by
  apply (Bound.basic G (.atom d) (product a c) (T.reindex a c d i)).congr
  intro n
  rw [T.selected_u,smul_smul,Units.inv_mul,one_smul]

def projection (a c d : S) (i : Fin (T.n (a,c,d))) (n : ℕ) :
    T.hom (product a c) (.atom d) :=
  ⟨(weight z a c d n : k) • (T.tri G z n).p a c d i,
   (Maps _ _).smul_mem _ (T.inBasis_p_mem _ _ _ _ _)⟩

theorem trace_projection (a c d : S) (i j : Fin (T.n (a,c,d))) (n : ℕ) :
    T.traceIso (.atom d) (product a c) (T.projection G z a c d i n)
      (T.basis (G n) (.atom d) (product a c) (T.reindex a c d j)) =
      if i = j then (T.d d : k) else 0 := by
  rw [T.traceIso_apply]
  change trace (((weight z a c d n : k) • _) * _) = _
  rw [Matrix.smul_mul,← Matrix.mul_smul,← T.selected_u,(T.tri G z n).dual]
  split
  · exact Matrix.trace_one
  · exact Matrix.trace_zero _ _

theorem dual_projection (a c d : S) (i : Fin (T.n (a,c,d))) (n : ℕ) :
    T.projection G z a c d i n = (T.d d : k) •
      (T.traceIso (.atom d) (product a c)).symm
        ((T.basis (G n) (.atom d) (product a c)).coord (T.reindex a c d i)) := by
  apply (T.traceIso (.atom d) (product a c)).injective
  rw [map_smul,LinearEquiv.apply_symm_apply]
  apply (T.basis (G n) (.atom d) (product a c)).ext
  intro l
  obtain ⟨j,rfl⟩ := (T.reindex a c d).surjective l
  simp only [T.trace_projection,LinearMap.smul_apply,Basis.coord_apply,Basis.repr_self_apply,
    smul_eq_mul,(T.reindex a c d).injective.eq_iff]
  by_cases he : i = j
  · subst j; simp
  · simp [he,Ne.symm he]

variable {T G} (D : T.Good N G)
include D

/-- In additive notation this is precisely the bound ν(d) − 2ν(N). -/
theorem projection_gap (a c d : S) (i : Fin (T.n (a,c,d))) :
    ∀ᶠ n in atTop, ∀ j, ((N : k)^2 * (T.d d : k)⁻¹) *
      (T.basis (G n) (product a c) (.atom d)).repr (T.projection G z a c d i n) j ∈ integers p := by
  filter_upwards [D.finite_gap (.atom d) (product a c)] with n hn j
  let A := T.basis (G n) (.atom d) (product a c)
  let B := T.basis (G n) (product a c) (.atom d)
  let x := (T.traceIso (.atom d) (product a c)).symm (A.coord (T.reindex a c d i))
  have h0 := (coordinate (localValue p) A).dualBasis.unit (T.reindex a c d i)
  rw [Basis.coe_dualBasis] at h0
  have h := hn.upper x
  rw [show T.traceIso (.atom d) (product a c) x = _ from LinearEquiv.apply_symm_apply _ _,
    h0] at h
  rw [T.dual_projection,map_smul,smul_apply,smul_eq_mul,mul_assoc,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (T.pos d).ne'),integral_iff,pow_two,AddValuation.map_mul,
    AddValuation.map_mul]
  exact h.trans (add_le_add_right ((coordinate (localValue p) B).coord x j) _)

theorem bounded_p (hN : N ≠ 0) (a c d : S) (i : Fin (T.n (a,c,d))) :
    T.Bound G (product a c) (.atom d)
      (fun n => (weight z a c d n : k) • (T.tri G z n).p a c d i) := by
  refine ⟨fun n => (T.projection G z a c d i n).property,fun j => ?_⟩
  exact Bdd.scaled (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN : (N : k) ≠ 0))
    (inv_ne_zero (Nat.cast_ne_zero.mpr (T.pos d).ne')))
    ((projection_gap z D a c d i).mono fun _ h => h j)

end LeanK6.Simple.Data
