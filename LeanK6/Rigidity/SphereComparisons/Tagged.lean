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

public import LeanK6.Rigidity.SphereComparisons.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5500


noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct LeanK6.PeriodMaps.InvariantIntegral

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J] {I : Type w}
variable (C : I → Label k J)
open DiskBraids

def literalTaggedEdge (C : I → Label k J) (T : Crossing k J)
    (P Q : List I) (i j : I) :
    (wordOf C (P ++ i :: j :: Q)).X ≃ₗ[k]
      (wordOf C (P ++ j :: i :: Q)).X :=
  (edge C T P.length (P ++ i :: j :: Q)).trans
    (changeOf C (exchange_pos P i j Q))

def literalTaggedReverseEdge
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) :
    (wordOf C (P ++ i :: j :: Q).reverse).X ≃ₗ[k]
      (wordOf C (P ++ j :: i :: Q).reverse).X :=
  ((changeOf C (literalReverseExchangeLeft P Q i j)).trans
    (literalTaggedEdge C (T.reverse hs) Q.reverse P.reverse j i)).trans
      (changeOf C (literalReverseExchangeLeft P Q j i).symm)

theorem sameRawReverseTag_cancel (D : I → Label k J)
    {p q : List I} (h : p = q) (v : (wordOf D q).X) :
    changeOf D h (changeOf D h.symm v) = v := by
  subst q
  rfl

theorem sameRawTerminalSeed_front (D : I → Label k J) (T : Crossing k J)
    (i j : I) (b : (D i).X ⊗[k] (D j).X) :
    front D T i j [] (sameRawTerminalSeed D i j b) =
      sameRawTerminalSeed D j i (T.block (D i).act (D j).act b) := by
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
      rw [sameRawTerminalSeed_tmul]
      calc
        _ = ∑ l, (D j).act (T.r l) y ⊗ₜ[k] ((D i).act (T.l l) x ⊗ₜ[k] (1 : k)) :=
          front_apply D T i j [] x y (1 : k)
        _ = ∑ l, sameRawTerminalSeed D j i
              ((D j).act (T.r l) y ⊗ₜ[k] (D i).act (T.l l) x) :=
          Finset.sum_congr rfl (fun l _ => (sameRawTerminalSeed_tmul D j i _ _).symm)
        _ = _ := by rw [Crossing.block_tmul, map_sum]

theorem sameRawTerminalEm_tagged_reverse (D : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (Q : List I) (i j : I) (v : (wordOf D Q.reverse).X)
    (t : (D j).X ⊗[k] (D i).X) :
    literalTaggedReverseEdge D T hs [] Q i j (sameRawTerminalEm D Q i j v t) =
      sameRawTerminalEm D Q j i v ((T.reverse hs).block (D j).act (D i).act t) := by
  let hin := literalReverseExchangeLeft ([] : List I) Q i j
  let hout := literalReverseExchangeLeft ([] : List I) Q j i
  let inBlock := sameRawTerminalSeed D j i t
  let T' := T.reverse hs
  change changeOf D hout.symm
      (changeOf D (exchange_pos Q.reverse j i [])
        (edge D T' Q.reverse.length (Q.reverse ++ j :: i :: [])
          (changeOf D hin (changeOf D hin.symm
            (joinOf D Q.reverse [j,i] (v ⊗ₜ[k] inBlock)))))) =
    changeOf D hout.symm (joinOf D Q.reverse [i,j]
      (v ⊗ₜ[k] sameRawTerminalSeed D i j (T'.block (D j).act (D i).act t)))

  rw [sameRawReverseTag_cancel D hin (joinOf D Q.reverse [j,i] (v ⊗ₜ[k] inBlock))]
  have hf : front D T' j i [] inBlock =
      sameRawTerminalSeed D i j (T'.block (D j).act (D i).act t) :=
    sameRawTerminalSeed_front D T' j i t
  calc
    _ = changeOf D hout.symm (joinOf D Q.reverse [i,j]
          (v ⊗ₜ[k] front D T' j i [] inBlock)) :=
      congrArg (fun z : (wordOf D (Q.reverse ++ [i,j])).X => changeOf D hout.symm z)
        (edge_prefix_join_read D T' Q.reverse [] j i v inBlock)
    _ = _ := by rw [hf]

theorem sameRawHead_front_symm_tmul
    (C : I → Label k J) (T : Crossing k J) (Q : List I) (i j : I)
    (x : (C i).X) (y : (C j).X) (z : (wordOf C Q).X) :
    (front C T i j Q).symm (y ⊗ₜ[k] (x ⊗ₜ[k] z)) =
      TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X
        (((T.block (C i).act (C j).act).symm (y ⊗ₜ[k] x)) ⊗ₜ[k] z) := by
  simp only [front, Crossing.adjacent, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  rfl

def SameRawGeneratorCovariance
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) : Prop :=
  let D := dualSimpleLabel ∘ C
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let K := reverseDualWordCarrier C
  let E := literalTaggedEdge C T P Q i j
  let R := literalTaggedReverseEdge D T hs P Q i j
  ∀ v, (K q).symm (R v) = ((K p).symm v).comp E.symm.toLinearMap

theorem sameRawGeneratorCovariance_emptyPrefix
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (Q : List I) (i j : I) : SameRawGeneratorCovariance C T hs [] Q i j := by
  let D := dualSimpleLabel ∘ C
  let p := i :: j :: Q
  let q := j :: i :: Q
  let K := reverseDualWordCarrier C
  let R := literalTaggedReverseEdge D T hs [] Q i j
  let E := literalTaggedEdge C T [] Q i j
  let tag := (literalReverseExchangeLeft ([] : List I) Q i j).symm
  let Jt := (joinOf D Q.reverse [j,i]).trans (changeOf D tag)
  let B := (D j).X ⊗[k] (D i).X
  let M : B ≃ₗ[k] (wordOf D [j,i]).X :=
    (TensorProduct.rid k B).symm.trans (TensorProduct.assoc k (D j).X (D i).X k)
  have hE : E = front C T i j Q := by
    ext u
    rfl
  change ∀ u : (wordOf D p.reverse).X,
    (K q).symm (R u) = ((K p).symm u).comp E.symm.toLinearMap
  intro u
  obtain ⟨w, rfl⟩ := Jt.surjective u
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, LinearMap.add_comp, hw, hw']
  | tmul v b =>
    obtain ⟨t, rfl⟩ := M.surjective b
    change (K q).symm (R (sameRawTerminalEm D Q i j v t)) =
      ((K p).symm (sameRawTerminalEm D Q i j v t)).comp E.symm.toLinearMap
    rw [hE]
    induction t using TensorProduct.inductionOn with
    | add t t' ht ht' => simp only [map_add, LinearMap.add_comp, ht, ht']
    | tmul g f =>
      apply TensorProduct.ext'
      intro y xz
      induction xz using TensorProduct.inductionOn with
      | add xz xz' h h' => simp only [TensorProduct.tmul_add, map_add, h, h']
      | tmul x z =>
        let T' := T.reverse hs
        let S := T'.block (D j).act (D i).act
        let U := T.block (C i).act (C j).act
        let a := ((K Q).symm v) z
        change ((K q).symm (R (sameRawTerminalEm D Q i j v (g ⊗ₜ[k] f))))
            (y ⊗ₜ[k] (x ⊗ₜ[k] z)) =
          ((K p).symm (sameRawTerminalEm D Q i j v (g ⊗ₜ[k] f)))
            ((front C T i j Q).symm (y ⊗ₜ[k] (x ⊗ₜ[k] z)))
        calc
          _ = LeanK6.ColoredSpheres.Braid.Crossing.revDualEval
              (k := k) (C j).X (C i).X (S (g ⊗ₜ[k] f)) (y ⊗ₜ[k] x) * a := by
            rw [sameRawTerminalEm_tagged_reverse D T hs Q i j v (g ⊗ₜ[k] f)]
            simpa only [TensorProduct.assoc_tmul] using
              (sameRawTerminalEm_eval_block C Q j i v (S (g ⊗ₜ[k] f)) (y ⊗ₜ[k] x) z)
          _ = LeanK6.ColoredSpheres.Braid.Crossing.revDualEval
              (k := k) (C i).X (C j).X (g ⊗ₜ[k] f) (U.symm (y ⊗ₜ[k] x)) * a := by
            exact congrArg (fun c : k => c * a)
              (LeanK6.ColoredSpheres.Braid.Crossing.reverseBlock_eval_eq_inverseTranspose_tmul
                T hs (C i).act (C j).act f g x y)
          _ = _ := by
            rw [sameRawHead_front_symm_tmul C T Q i j x y z]
            exact (sameRawTerminalEm_eval_block C Q i j v (g ⊗ₜ[k] f)
              (U.symm (y ⊗ₜ[k] x)) z).symm

theorem sameTaggedJoin_doubleCons_tmul
    (C : I → Label k J) (i j : I) (L S : List I)
    (x : (C i).X) (y : (C j).X) (z : (wordOf C L).X) (w : (wordOf C S).X) :
    joinOf C (i :: j :: L) S ((x ⊗ₜ[k] (y ⊗ₜ[k] z)) ⊗ₜ[k] w) =
      x ⊗ₜ[k] (y ⊗ₜ[k] joinOf C L S (z ⊗ₜ[k] w)) := by
  calc
    _ = x ⊗ₜ[k] joinOf C (j :: L) S ((y ⊗ₜ[k] z) ⊗ₜ[k] w) :=
      join_cons C i (j :: L) S x (y ⊗ₜ[k] z) w
    _ = _ :=
      congrArg (fun a : (wordOf C ((j :: L) ++ S)).X => x ⊗ₜ[k] a)
        (join_cons C j L S y z w)

theorem sameTaggedFront_joinSuffix
    (C : I → Label k J) (T : Crossing k J)
    (i j : I) (L S : List I) (u : (wordOf C (i :: j :: L)).X)
    (w : (wordOf C S).X) :
    front C T i j (L ++ S) (joinOf C (i :: j :: L) S (u ⊗ₜ[k] w)) =
      joinOf C (j :: i :: L) S (front C T i j L u ⊗ₜ[k] w) := by
  change (C i).X ⊗[k] ((C j).X ⊗[k] (wordOf C L).X) at u
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | add yz yz' hy hy' => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hy']
    | tmul y z =>
      rw [sameTaggedJoin_doubleCons_tmul C i j L S x y z w]
      calc
        _ = ∑ l, (C j).act (T.r l) y ⊗ₜ[k]
              ((C i).act (T.l l) x ⊗ₜ[k] joinOf C L S (z ⊗ₜ[k] w)) :=
          front_apply C T i j (L ++ S) x y (joinOf C L S (z ⊗ₜ[k] w))
        _ = joinOf C (j :: i :: L) S
              ((∑ l, (C j).act (T.r l) y ⊗ₜ[k] ((C i).act (T.l l) x ⊗ₜ[k] z)) ⊗ₜ[k] w) := by
          rw [TensorProduct.sum_tmul, map_sum]
          exact Finset.sum_congr rfl (fun l _ =>
            (sameTaggedJoin_doubleCons_tmul C j i L S
              ((C j).act (T.r l) y) ((C i).act (T.l l) x) z w).symm)
        _ = _ :=
          congrArg (fun a : (wordOf C (j :: i :: L)).X =>
            joinOf C (j :: i :: L) S (a ⊗ₜ[k] w))
            (front_apply C T i j L x y z).symm

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
