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

public import LeanK6.Algebra.Splittings.CutBases
public import LeanK6.TensorNorms.Filtrations.PairingGap

@[expose] public section

/-!
# Orthogonal central columns for the cuts of §7

The basis is adapted to the norm on the central morphism space, which may have
dimension zero.
-/
noncomputable section
namespace LeanK6.Power.Half
open Matrix LeanK6.GroundField Module
open scoped Kronecker

variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]
open LeanK6.Orthogonal

/-- The normalizing basis can be chosen after fixing the finite table.
The rows return precisely its coordinates on the projector image. -/
theorem adapted (E : Matrix V V K) (he : E * E = E) {w : AddValuation K (WithTop ℝ)}
    (ball : ScalarBalls w) (full : Function.Surjective w)
    {s : LinearMap.range E.toLin' → WithTop ℝ} (hs : IsNorm w s) :
    ∃ C : Cut E, ∀ z : LinearMap.range E.toLin', ∀ t,
      t ≤ s z ↔ ∀ j, t ≤ w ((C.p *ᵥ z.val) j) := by
  obtain ⟨B,hB⟩ := hs.basis ball full
  let f := E.toLin'
  let S := LinearMap.range f
  let e := B.equivFun
  let a := S.subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp f.rangeRestrict
  have h : f.comp f = f := by
    change E.toLin'.comp E.toLin' = E.toLin'
    rw [← Matrix.toLin'_mul,he]
  have hab : a.comp b = f := by
    apply LinearMap.ext
    intro v
    change (e.symm (e (f.rangeRestrict v))).val = f v
    rw [e.symm_apply_apply]
    rfl
  have hba : b.comp a = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change e (f.rangeRestrict (e.symm v : S)) = v
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    obtain ⟨z,hz⟩ := (e.symm v).property
    change f ↑(e.symm v) = ↑(e.symm v)
    rw [← hz]
    exact LinearMap.congr_fun h z

  have hip : a.toMatrix' * b.toMatrix' = E := by
    rw [← LinearMap.toMatrix'_comp,hab]
    exact LinearMap.toMatrix'_toLin' E
  have hpi : b.toMatrix' * a.toMatrix' = 1 := by
    rw [← LinearMap.toMatrix'_comp,hba,LinearMap.toMatrix'_id]
  refine ⟨⟨finrank K S,a.toMatrix',b.toMatrix',hip,hpi⟩,?_⟩
  intro z t
  have hz : f.rangeRestrict z.val = z := by
    apply Subtype.ext
    obtain ⟨y,hy⟩ := z.property
    change f z.val = z.val
    rw [← hy]
    exact LinearMap.congr_fun h y
  change t ≤ s z ↔ ∀ j, t ≤ w ((b.toMatrix' *ᵥ z.val) j)
  rw [LinearMap.toMatrix'_mulVec]
  change t ≤ s z ↔ ∀ j, t ≤ w ((B.equivFun (f.rangeRestrict z.val)) j)
  rw [hz,Basis.equivFun_apply]
  exact hB z t


end LeanK6.Power.Half

namespace LeanK6.Power.Half.Split
open Matrix Module LeanK6.GroundField LeanK6.TraceBounds.Center LeanK6.Orthogonal

variable {K : Type} [Field K] {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {V : Type} [Fintype V] [DecidableEq V]
    (R : Action (matrixTable d) K V) (D : ∀ a, Cut (R.pieces.E a)) (i : Fin n)

abbrev Corner := LinearMap.range (R.pieces.E i).toLin'

theorem fixed (z : Corner R i) : R.pieces.E i *ᵥ z.val = z.val := by
  obtain ⟨y,hy⟩ := z.property
  rw [← hy,Matrix.toLin'_apply,Matrix.mulVec_mulVec,R.pieces.idem]

def first (f : Columns R i) : Corner R i := by
  let z : V → K := fun a => f.val a 0
  refine ⟨z,z,?_⟩
  ext a
  have h := f.property ⟨i,0,0⟩
  rw [unit_diag] at h
  have he := congrArg (fun M => M a 0) h.symm
  simpa [Matrix.mul_apply,Matrix.single,z,Action.pieces,Matrix.mulVec,dotProduct] using he

theorem proj_zero (a : Fin (D i).rank) (z : V) :
    row R D ⟨i,a⟩ 0 z = (D i).p a z := by
  change ((D i).p * R.pieces.E i) a z = _
  have h := congrArg (fun M => (D i).p * M) (D i).ip
  change (D i).p * ((D i).i * (D i).p) = (D i).p * R.pieces.E i at h
  rw [← Matrix.mul_assoc,(D i).pi,Matrix.one_mul] at h
  rw [← h]

theorem first_coordinates (f : Columns R i) :
    (D i).p *ᵥ (first R i f).val = colEquiv R D i f := by
  funext a
  change _ = (row R D ⟨i,a⟩ * f.val) 0 0
  rw [Matrix.mul_apply]
  simp only [proj_zero]
  rfl

def liftFirst : Corner R i →ₗ[K] Columns R i :=
  (colEquiv R D i).symm.toLinearMap.comp
    ((D i).p.toLin'.comp (Corner R i).subtype)

theorem lift_inj : Function.Injective (liftFirst R D i) := by
  intro v u h
  have h' : (D i).p *ᵥ v.val = (D i).p *ᵥ u.val :=
    (colEquiv R D i).symm.injective h
  have hh := congrArg (fun c => (D i).i *ᵥ c) h'
  simp only [Matrix.mulVec_mulVec,(D i).ip,fixed] at hh
  exact Subtype.ext hh

theorem lift_first (f : Columns R i) : liftFirst R D i (first R i f) = f := by
  change (colEquiv R D i).symm ((D i).p *ᵥ (first R i f).val) = f
  rw [first_coordinates,LinearEquiv.symm_apply_apply]

variable {w : AddValuation K (WithTop ℝ)}

theorem orthogonal_cuts (s : ∀ i, Columns R i → WithTop ℝ)
    (h : ∀ i, IsNorm w (s i)) (ball : ScalarBalls w) (full : Function.Surjective w) :
    ∃ F : ∀ a, Cut (R.pieces.E a), ∀ i, IsONB w (s i) (colBasis R F i) := by
  let L := fun i => liftFirst R (fun a => cut _ (R.pieces.idem a)) i
  have hl (i : Fin n) : IsNorm w (s i ∘ L i) :=
    (h i).pullback _ (lift_inj R _ i)
  choose F hF using fun i => adapted _ (R.pieces.idem i) ball full (hl i)
  refine ⟨F,fun i f t => ?_⟩
  have he := hF i (first R i f) t
  simp only [Function.comp_apply,L,lift_first,first_coordinates] at he
  simpa only [colBasis,Basis.ofEquivFun_repr_apply] using he

variable [CharZero K]

theorem row_value {s : Columns R i → WithTop ℝ} {r : Rows R i → WithTop ℝ}
    (hs : IsONB w s (colBasis R D i)) {C : WithTop ℝ}
    (h : PairingGap w s r (traceEquiv R D i) C) (a : Fin (D i).rank) :
    w (d i : K) ≤ C + r (proj R D i a) := by
  have hr := h.upper (rowBasis R D i a)
  rwa [traceEquiv,weighted_row,hs.dualBasis.norm.smul,hs.dualBasis.unit,
    add_zero,rowBasis_apply] at hr

end LeanK6.Power.Half.Split
