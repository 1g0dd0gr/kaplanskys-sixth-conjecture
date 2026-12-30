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

public import LeanK6.Rigidity.SphereComparisons.Reflection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids
universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d)
  (hs : Function.Involutive (antipode k (A := J)))
  (T : Crossing k J)

open LeanK6.TraceBounds.AntipodeTrace

section BraidTrack
universe w
variable {I : Type w}

theorem tracks_retag_both
    {m : ℕ} (C : I → Label k J) (T : Crossing k J) (g : DiskBraids.Disk m)
    {p p' q q' : List I}
    (σ : p' = p) (τ : q = q')
    (f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X)
    (h : Tracks C T g f) :
    Tracks C T g (((changeOf C σ).trans f).trans (changeOf C τ)) := by
  subst p'
  subst q'
  intro x
  exact h x

theorem track_change_comp
    (C : I → Label k J) {a b c : List I} (s : a = b) (t : b = c)
    (u : (wordOf C a).X) :
    changeOf C t (changeOf C s u) = changeOf C (s.trans t) u := by
  subst b
  subst c
  rfl

theorem literalTaggedReverseEdge_track
    {m : ℕ} (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) (hm : (P ++ i :: j :: Q).length = m) :
    Tracks C (T.reverse hs) (gen m Q.reverse.length)
      (literalTaggedReverseEdge C T hs P Q i j) := by
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let p' := Q.reverse ++ j :: i :: P.reverse
  let hin : p.reverse = p' := literalReverseExchangeLeft P Q i j
  let hout := literalReverseExchangeLeft P Q j i
  let s := exchange_pos Q.reverse j i P.reverse
  let τ := s.trans hout.symm
  let T' := T.reverse hs
  have hlen : p'.length = m := by
    calc
      _ = p.reverse.length := congrArg List.length hin.symm
      _ = p.length := List.length_reverse
      _ = m := hm
  have ht := tracks_retag_both C T' _ hin τ _
    (track_edge C T' Q.reverse.length (p := p') hlen)
  intro x
  let u := edge C T' Q.reverse.length p' (changeOf C hin x)
  have hc : changeOf C hout.symm (changeOf C s u) = changeOf C τ u :=
    track_change_comp C s hout.symm u
  have ht' := ht x
  change braidOf C T' m (gen m Q.reverse.length) (cell C p.reverse x) =
    cell C q.reverse (changeOf C τ u) at ht'
  change braidOf C T' m (gen m Q.reverse.length) (cell C p.reverse x) =
    cell C q.reverse (changeOf C hout.symm (changeOf C s u))
  exact ht'.trans (congrArg (cell C q.reverse) hc.symm)

theorem literalTaggedEdge_track
    {m : ℕ} (C : I → Label k J) (T : Crossing k J)
    (P Q : List I) (i j : I) (hm : (P ++ i :: j :: Q).length = m) :
    Tracks C T (gen m P.length) (literalTaggedEdge C T P Q i j) := by
  have h := tracks_retag_both C T _
    (rfl : (P ++ i :: j :: Q) = (P ++ i :: j :: Q)) (exchange_pos P i j Q) _
    (track_edge C T P.length (p := P ++ i :: j :: Q) hm)
  intro x
  exact h x

theorem original_positiveBack_tagged_square
    {m : ℕ} (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I)
    (hp : (P ++ i :: j :: Q).length = m)
    (hq : (P ++ j :: i :: Q).length = m) :
    (literalTaggedReverseEdge C T hs P Q i j).trans
        (positiveBack C (T.reverse hs) (P ++ j :: i :: Q) hq) =
      (positiveBack C (T.reverse hs) (P ++ i :: j :: Q) hp).trans
        (literalTaggedEdge C (T.reverse hs) P Q i j) := by
  let T' := T.reverse hs
  let Δ := positiveTriangle m (m - 1)
  let R := literalTaggedReverseEdge C T hs P Q i j
  let L := literalTaggedEdge C T' P Q i j
  let Ap := positiveBack C T' (P ++ i :: j :: Q) hp
  let Aq := positiveBack C T' (P ++ j :: i :: Q) hq
  have hR : Tracks C T' (gen m Q.reverse.length) R :=
    literalTaggedReverseEdge_track C T hs P Q i j hp
  have hL : Tracks C T' (gen m P.length) L :=
    literalTaggedEdge_track C T' P Q i j hp
  have hAp : Tracks C T' Δ Ap := positiveBack_tracks C T' _ hp
  have hAq : Tracks C T' Δ Aq := positiveBack_tracks C T' _ hq
  have h₁ : Tracks C T' (Δ * gen m Q.reverse.length) (R.trans Aq) := hR.cat hAq
  have h₂ : Tracks C T' (gen m P.length * Δ) (Ap.trans L) := hAp.cat hL
  have hl := hp
  simp only [List.length_append, List.length_cons] at hl
  have ht : m - 1 < m := by omega
  have hi : Q.reverse.length < m - 1 := by rw [List.length_reverse]; omega
  have hidx : (m - 1) - 1 - Q.reverse.length = P.length := by
    rw [List.length_reverse]
    omega
  have he : Δ * gen m Q.reverse.length = gen m P.length * Δ := by
    simpa only [hidx, Δ] using
      (positiveTriangle_generator_reverse m (m - 1) Q.reverse.length ht hi)
  rw [he] at h₁
  exact Tracks.unique h₁ h₂

theorem positiveBack_equiv
    {m : ℕ} (Cphys : I → Label k J) (T₀ : Crossing k J) (r : List I) (hm : r.length = m) :
    Equivariant (wordOf Cphys r.reverse).act (wordOf Cphys r).act
      (positiveBack Cphys T₀ r hm).toLinearMap := by
  have hr : r.reverse.length = m := by simpa only [List.length_reverse] using hm
  have hcol : shuffle m (positiveTriangle m (m - 1)) r.reverse = r := by
    simpa only [List.length_reverse, hm, List.reverse_reverse] using
      (positiveTriangle_shuffle_reverse m r.reverse hr)
  obtain ⟨A, hA, hwalk, _⟩ :=
    track_exists Cphys T₀ (positiveTriangle m (m - 1)) hr hcol
  have hsame : A = positiveBack Cphys T₀ r hm :=
    hA.unique (positiveBack_tracks Cphys T₀ r hm)
  rw [← hsame]
  exact hwalk.equiv

end BraidTrack

local notation "RAW" => (dualSimpleLabel ∘ letter e)
local notation "PHYS" => (chosenPhysicalDualFamily e hs)
local notation "COLOR" => (dualColorEquiv e hs)
local notation "PW" => (wordOf_pointwiseTransport RAW PHYS COLOR)

theorem invPositive_right_square
    {Vₚ Vq Wₚ Wq Zₚ Zq : Type*}
    [AddCommGroup Vₚ] [Module k Vₚ] [AddCommGroup Vq] [Module k Vq]
    [AddCommGroup Wₚ] [Module k Wₚ] [AddCommGroup Wq] [Module k Wq]
    [AddCommGroup Zₚ] [Module k Zₚ] [AddCommGroup Zq] [Module k Zq]
    (L0 : Vₚ ≃ₗ[k] Vq) (L1 : Wₚ ≃ₗ[k] Wq) (R1 : Zₚ ≃ₗ[k] Zq)
    (Fp : Vₚ ≃ₗ[k] Wₚ) (Fq : Vq ≃ₗ[k] Wq)
    (A_p : Zₚ ≃ₗ[k] Wₚ) (A_q : Zq ≃ₗ[k] Wq)
    (hpos : R1.trans A_q = A_p.trans L1)
    (hcolor : ∀ z, Fq (L0 z) = L1 (Fp z)) (z : Vₚ) :
    (Fq.trans A_q.symm) (L0 z) = R1 ((Fp.trans A_p.symm) z) := by
  apply A_q.injective
  change A_q (A_q.symm (Fq (L0 z))) = A_q (R1 (A_p.symm (Fp z)))
  rw [LinearEquiv.apply_symm_apply, hcolor]
  have h := DFunLike.congr_fun hpos (A_p.symm (Fp z))
  change A_q (R1 (A_p.symm (Fp z))) = L1 (A_p (A_p.symm (Fp z))) at h
  simpa only [LinearEquiv.apply_symm_apply] using h.symm

def originalInversePositivePhysical
    {m : ℕ} (r : List (Fin n)) (hr : r.length = m) :
    (wordOf RAW r).X ≃ₗ[k] (wordOf PHYS r.reverse).X :=
  (PW r).trans (positiveBack PHYS (T.reverse hs) r hr).symm

theorem originalInversePositivePhysical_tagged_square
    {m : ℕ} (P Q : List (Fin n)) (i j : Fin n)
    (hp : (P ++ i :: j :: Q).length = m)
    (hq : (P ++ j :: i :: Q).length = m)
    (x : (wordOf RAW (P ++ i :: j :: Q)).X) :
    originalInversePositivePhysical e hs T (P ++ j :: i :: Q) hq
        (literalTaggedEdge RAW (T.reverse hs) P Q i j x) =
      literalTaggedReverseEdge PHYS T hs P Q i j
        (originalInversePositivePhysical e hs T (P ++ i :: j :: Q) hp x) := by
  have hc : ∀ z : (wordOf RAW (P ++ i :: j :: Q)).X,
      PW (P ++ j :: i :: Q) (literalTaggedEdge RAW (T.reverse hs) P Q i j z) =
        literalTaggedEdge PHYS (T.reverse hs) P Q i j (PW (P ++ i :: j :: Q) z) := by
    intro z
    exact sameTagPhysicalWord_edge_pos RAW PHYS COLOR (T.reverse hs)
      (dualColorEquiv_equiv e hs) P Q i j z
  exact invPositive_right_square _ _ _ _ _ _ _
    (original_positiveBack_tagged_square PHYS T hs P Q i j hp hq) hc x

theorem originalInversePositivePhysical_equiv
    {m : ℕ} (r : List (Fin n)) (hr : r.length = m) :
    Equivariant (wordOf RAW r).act (wordOf PHYS r.reverse).act
      (originalInversePositivePhysical e hs T r hr).toLinearMap :=
  equivariant_trans _ _
    (wordOf_pointwiseTransport_equiv RAW PHYS COLOR
      (dualColorEquiv_equiv e hs) r)
    (equiv_symm _ _ _ (positiveBack_equiv PHYS (T.reverse hs) r hr))

def originalInversePositivePhysical_onInv
    {m : ℕ} (r : List (Fin n)) (hr : r.length = m) :
    invSpace (wordOf RAW r).act ≃ₗ[k] invSpace (wordOf PHYS r.reverse).act :=
  onInvEquiv _ _ (originalInversePositivePhysical e hs T r hr)
    (originalInversePositivePhysical_equiv e hs T r hr)

theorem originalInversePositivePhysical_onInv_tagged_square
    {m : ℕ} (P Q : List (Fin n)) (i j : Fin n)
    (hp : (P ++ i :: j :: Q).length = m)
    (hq : (P ++ j :: i :: Q).length = m)
    (z : invSpace (wordOf RAW (P ++ i :: j :: Q)).act) :
    originalInversePositivePhysical_onInv e hs T (P ++ j :: i :: Q) hq
        (literalTaggedEdge_onInv RAW (T.reverse hs) P Q i j z) =
      literalTaggedReverseEdge_onInv PHYS T hs P Q i j
        (originalInversePositivePhysical_onInv e hs T (P ++ i :: j :: Q) hp z) := by
  apply Subtype.ext
  exact originalInversePositivePhysical_tagged_square e hs T P Q i j hp hq z.val

theorem originalSp_rightFactor_tagged
    {m : ℕ} (H : Integral k J) (P Q : List (Fin n)) (i j : Fin n)
    (hp : (P ++ i :: j :: Q).length = m) (hq : (P ++ j :: i :: Q).length = m)
    (z : invSpace (wordOf RAW (P ++ i :: j :: Q)).act) :
    let p := P ++ i :: j :: Q
    let q := P ++ j :: i :: Q
    let U := literalTaggedEdge_onInv (letter e) T P Q i j
    let Uraw := literalTaggedEdge_onInv RAW (T.reverse hs) P Q i j
    let Bp := originalInversePositivePhysical_onInv e hs T p hp
    let Bq := originalInversePositivePhysical_onInv e hs T q hq
    (Bq.trans (dualInvariantWordEquiv e hs H q).symm) (Uraw z) =
      ((Bp.trans (dualInvariantWordEquiv e hs H p).symm) z).comp U.symm.toLinearMap := by
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let U := literalTaggedEdge_onInv (letter e) T P Q i j
  let Uraw := literalTaggedEdge_onInv RAW (T.reverse hs) P Q i j
  let V := literalTaggedReverseEdge_onInv PHYS T hs P Q i j
  let Bp := originalInversePositivePhysical_onInv e hs T p hp
  let Bq := originalInversePositivePhysical_onInv e hs T q hq
  let ℓ := (dualInvariantWordEquiv e hs H p).symm (Bp z)
  have hB : Bq (Uraw z) = V (Bp z) :=
    originalInversePositivePhysical_onInv_tagged_square e hs T P Q i j hp hq z
  apply (dualInvariantWordEquiv e hs H q).injective
  change dualInvariantWordEquiv e hs H q
      ((dualInvariantWordEquiv e hs H q).symm (Bq (Uraw z))) =
    dualInvariantWordEquiv e hs H q (ℓ.comp U.symm.toLinearMap)
  rw [LinearEquiv.apply_symm_apply, hB]
  calc
    _ = V (dualInvariantWordEquiv e hs H p ℓ) :=
      congrArg V ((dualInvariantWordEquiv e hs H p).apply_symm_apply (Bp z)).symm
    _ = _ := dualInvariantWordEquiv_tagged_contragredient e hs T H P Q i j ℓ

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
