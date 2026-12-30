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

public import LeanK6.LinkInvariants.RibbonTangles.Arity
public import LeanK6.LinkInvariants.RibbonTangles.Coordinates
public import LeanK6.LinkInvariants.RibbonTangles.Placement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # All structural tensors are realized without extra coupons (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots
open LeanK6.TraceBounds

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : Slot ι → K} {b : Basis ι K H} {hb : Fits b t}

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord


open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

namespace Realization

variable [CharZero K] [∀ i, NeZero (d i)]
    (r : Realization t (read b) J) (ρ : J ≃ₐ[K] SplitAlg K d) (L : Integral K J)
    {U V W Z : Letter.{0} t (read b)}


theorem tensor_arrow (u : Form b hb U) (v : Form b hb V)
    (w : Form b hb W) (z : Form b hb Z) :
    Signed.Arrow
      (((r.word ρ u).wire (r.word ρ v)).tensor ((r.word ρ w).wire (r.word ρ z)))
      ((r.word ρ (u.tensor w)).wire (r.word ρ (v.tensor z)))
      (Rep.weave r.T (r.act U) (r.act V) (r.act W) (r.act Z)) := by
  have h := Signed.product (r.word ρ u) (r.word ρ v) (r.word ρ w) (r.word ρ z)
  refine ⟨?_,h.diagram⟩
  change Rep.Hom _ (Rep.cable
    (r.act (Letter.tensor b hb (read_valid b hb) U W))
    (r.act (Letter.tensor b hb (read_valid b hb) V Z))) _
  rw [r.act_tensor hb,r.act_tensor hb]
  exact h.hom

/-- On the last vertex type the initial factor is `N²`. It stays separate
from the inverse tensor through every spanning-tree join. -/
theorem structural [Module.Finite K J]
    (s : Function.Involutive (HopfAlgebra.antipode K (A := H))) (N : ℕ) :
    Structural s N (Pack.drawn (r.cable (hb := hb) ρ L)) := by
  intro a c F h
  cases h with
  | @constant U V u v f hf hfree m B =>
      have h := Signed.point (r.word ρ u) (r.word ρ v)
        (r.encode U V ⟨f,hf⟩).property (r.realized ρ hfree)
      refine ⟨by simp,_,Pack.point _ (color u v B) h,fun x y => ?_⟩
      simpa [Realization.encode] using (r.read_out ρ L u v B (x 0) f hf).symm
  | @comp U V W u v w i j k A B C =>
      have h := Signed.compose (r.word ρ u) (r.word ρ v) (r.word ρ w)
      refine ⟨by simp,_,Pack.binary _ (color v w A) (color u v B) (color u w C) h,fun x y => ?_⟩
      have e := r.read_out ρ L u w C (x 0) _ (Maps.comp (A (y 0)).property (B (y 1)).property)
      rw [← Signed.composition_columns (r.word ρ u) (r.word ρ v) (r.word ρ w)
        (A (y 0)).val (B (y 1)).val (r.encode V W (A (y 0))).property] at e
      simpa [Realization.cable, Cable.wire, Realization.basis, Realization.encode, color] using e.symm
  | @tensor U V W Z u v w z i j k A B C =>
      refine ⟨by simp,_,Pack.binary _ (color u v A) (color w z B)
        (color (u.tensor w) (v.tensor z) C) (r.tensor_arrow ρ u v w z),fun x y => ?_⟩
      have e := r.read_out ρ L (u.tensor w) (v.tensor z) C (x 0) _
        (Maps.tensor b hb (A (y 0)).property (B (y 1)).property)
      have hcol := Signed.product_columns (r.word ρ u) (r.word ρ v) (r.word ρ w) (r.word ρ z)
        (A (y 0)).val (B (y 1)).val (r.encode U V (A (y 0))).property
      let row : Matrix Unit ((U.V × W.V) × (V.V × Z.V)) K :=
        (r.cable ρ L (color (u.tensor w) (v.tensor z) C)).row (x 0)
      have hrow := congrArg (fun q : Matrix ((U.V × W.V) × (V.V × Z.V)) Unit K =>
        (row * q) () ()) hcol
      simpa [Realization.cable, Cable.wire, Realization.basis, Realization.encode, color, row] using
        (hrow.trans e).symm
  | pair u v A B =>
      refine ⟨by simp,_,Pack.trace _ (color u v A) (color v u B)
        (Signed.pairing (r.word ρ u) (r.word ρ v)),fun x y => ?_⟩
      simpa using (r.read_pair ρ L u v A B (y 0) (y 1)).symm
  | inverse u v A B e he =>
      refine ⟨by simp,_,Pack.cotrace _ (color u v A) (color v u B)
        (Signed.inverse_pairing (r.word ρ u) (r.word ρ v)),fun x y => ?_⟩
      simp [(r.read_inverse ρ L u v A B e he (x 0) (x 1)).symm]

end Realization
end LeanK6.Ribbon
