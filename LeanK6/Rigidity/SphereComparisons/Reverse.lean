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

public import LeanK6.Rigidity.SphereComparisons.InvariantDuals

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

def sameRawBackInsert (i : I) (p : List I)
    (v : (wordOf (dualSimpleLabel ∘ C) p.reverse).X)
    (f : Dual k (C i).X) :
    (wordOf (dualSimpleLabel ∘ C) (i :: p).reverse).X :=
  changeOf (dualSimpleLabel ∘ C) (List.reverse_cons (a := i) (as := p)).symm
    (joinOf (dualSimpleLabel ∘ C) p.reverse [i]
      (v ⊗ₜ[k] (TensorProduct.rid k (Dual k (C i).X)).symm f))

theorem sameRawBackInsert_eval (i : I) (p : List I)
    (v : (wordOf (dualSimpleLabel ∘ C) p.reverse).X)
    (f : Dual k (C i).X) (x : (C i).X) (y : (wordOf C p).X) :
    ((reverseDualWordCarrier C (i :: p)).symm (sameRawBackInsert C i p v f))
      (x ⊗ₜ[k] y) =
      f x * ((reverseDualWordCarrier C p).symm v) y := by
  obtain ⟨a, rfl⟩ := (reverseDualWordCarrier C p).surjective v
  let D : I → Label k J := dualSimpleLabel ∘ C
  let K := reverseDualWordCarrier C p
  let I₁ : Dual k (C i).X ≃ₗ[k] (wordOf D [i]).X :=
    (TensorProduct.rid k (Dual k (C i).X)).symm
  let L := sameReverseDualPair (k := k) (V := (C i).X) (W := (wordOf C p).X)
  let hcast : p.reverse ++ [i] = (i :: p).reverse :=
    (List.reverse_cons (a := i) (as := p)).symm
  have h : reverseDualWordCarrier C (i :: p) (L (a ⊗ₜ[k] f)) =
      sameRawBackInsert C i p (K a) f := by
    change changeOf D hcast (joinOf D p.reverse [i]
        (TensorProduct.congr K I₁ (L.symm (L (a ⊗ₜ[k] f))))) =
      changeOf D hcast (joinOf D p.reverse [i] (K a ⊗ₜ[k] I₁ f))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg
      (fun z : (wordOf D p.reverse).X ⊗[k] (wordOf D [i]).X =>
        changeOf D hcast (joinOf D p.reverse [i] z))
      (TensorProduct.congr_tmul K I₁ a f)
  rw [← h]
  simp only [LinearEquiv.symm_apply_apply]
  exact sameReverseDualPair_tmul (k := k) (V := (C i).X) (W := (wordOf C p).X) a f x y

theorem sameRawJoin_changeLeft {p p' q : List I} (h : p = p')
    (v : (wordOf (dualSimpleLabel ∘ C) p).X) (w : (wordOf (dualSimpleLabel ∘ C) q).X) :
    changeOf (dualSimpleLabel ∘ C) (congrArg (fun t => t ++ q) h) (joinOf (dualSimpleLabel ∘ C) p q (v ⊗ₜ[k] w)) =
      joinOf (dualSimpleLabel ∘ C) p' q (changeOf (dualSimpleLabel ∘ C) h v ⊗ₜ[k] w) := by
  subst p'
  rfl

theorem sameRawChange_comp {p q r : List I} (h : p = q) (h' : q = r)
    (v : (wordOf (dualSimpleLabel ∘ C) p).X) :
    changeOf (dualSimpleLabel ∘ C) h' (changeOf (dualSimpleLabel ∘ C) h v) = changeOf (dualSimpleLabel ∘ C) (h.trans h') v := by
  subst q
  subst r
  rfl

theorem literalReverseExchangeLeft (P Q : List I) (i j : I) :
    (P ++ i :: j :: Q).reverse = Q.reverse ++ j :: i :: P.reverse := by
  simp [List.reverse_append, List.reverse_cons, List.append_assoc]

def sameRawTerminalSeed (D : I → Label k J) (i j : I) :
    (D i).X ⊗[k] (D j).X →ₗ[k] (wordOf D [i,j]).X :=
  (TensorProduct.assoc k (D i).X (D j).X k).toLinearMap.comp
    (TensorProduct.rid k ((D i).X ⊗[k] (D j).X)).symm.toLinearMap

theorem sameRawTerminalSeed_tmul (D : I → Label k J) (i j : I)
    (x : (D i).X) (y : (D j).X) :
    sameRawTerminalSeed D i j (x ⊗ₜ[k] y) = x ⊗ₜ[k] (y ⊗ₜ[k] (1 : k)) := by
  change TensorProduct.assoc k (D i).X (D j).X k
    ((TensorProduct.rid k ((D i).X ⊗[k] (D j).X)).symm (x ⊗ₜ[k] y)) = _
  rw [TensorProduct.rid_symm_apply, TensorProduct.assoc_tmul]

theorem sameRawTerminalSingletonJoin_eq_seed (D : I → Label k J) (i j : I)
    (x : (D i).X) (y : (D j).X) :
    joinOf D [i] [j]
      ((TensorProduct.rid k (D i).X).symm x ⊗ₜ[k]
        (TensorProduct.rid k (D j).X).symm y) =
      sameRawTerminalSeed D i j (x ⊗ₜ[k] y) := by
  rw [sameRawTerminalSeed_tmul, TensorProduct.rid_symm_apply, TensorProduct.rid_symm_apply]
  calc
    _ = x ⊗ₜ[k] joinOf D [] [j] ((1 : k) ⊗ₜ[k] (y ⊗ₜ[k] (1 : k))) :=
      join_cons D i [] [j] x (1 : k) (y ⊗ₜ[k] (1 : k))
    _ = _ := congrArg (fun z : (wordOf D [j]).X => x ⊗ₜ[k] z)
      ((join_nil D [j] (1 : k) (y ⊗ₜ[k] (1 : k))).trans (one_smul k _))

def sameRawTerminalEm (D : I → Label k J) (Q : List I) (i j : I)
    (v : (wordOf D Q.reverse).X) :
    (D j).X ⊗[k] (D i).X →ₗ[k] (wordOf D (i :: j :: Q).reverse).X :=
  (changeOf D (literalReverseExchangeLeft ([] : List I) Q i j).symm).toLinearMap.comp
    ((joinOf D Q.reverse [j,i]).toLinearMap.comp
      ((TensorProduct.mk k (wordOf D Q.reverse).X (wordOf D [j,i]).X v).comp
        (sameRawTerminalSeed D j i)))

theorem sameRawTerminalEm_pure_read
    (C : I → Label k J) (Q : List I) (i j : I)
    (v : (wordOf (dualSimpleLabel ∘ C) Q.reverse).X)
    (g : Dual k (C j).X) (f : Dual k (C i).X) :
    sameRawTerminalEm (dualSimpleLabel ∘ C) Q i j v (g ⊗ₜ[k] f) =
      sameRawBackInsert C i (j :: Q) (sameRawBackInsert C j Q v g) f := by
  let D := dualSimpleLabel ∘ C
  let hj := (literalReverseExchangeLeft ([] : List I) Q i j).symm
  let h₁ : Q.reverse ++ [j] = (j :: Q).reverse :=
    (List.reverse_cons (a := j) (as := Q)).symm
  let h₂ : (j :: Q).reverse ++ [i] = (i :: j :: Q).reverse :=
    (List.reverse_cons (a := i) (as := j :: Q)).symm
  let u := (TensorProduct.rid k (Dual k (C j).X)).symm g
  let w := (TensorProduct.rid k (Dual k (C i).X)).symm f

  have hseed : sameRawTerminalSeed D j i (g ⊗ₜ[k] f) =
      joinOf D [j] [i] (u ⊗ₜ[k] w) :=
    (sameRawTerminalSingletonJoin_eq_seed D j i
      (show (D j).X from g) (show (D i).X from f)).symm
  change changeOf D hj (joinOf D Q.reverse [j,i]
      (v ⊗ₜ[k] sameRawTerminalSeed D j i (g ⊗ₜ[k] f))) =
    changeOf D h₂ (joinOf D (j :: Q).reverse [i]
      (changeOf D h₁ (joinOf D Q.reverse [j] (v ⊗ₜ[k] u)) ⊗ₜ[k] w))
  rw [hseed]
  let B : (wordOf D (Q.reverse ++ [j])).X := joinOf D Q.reverse [j] (v ⊗ₜ[k] u)
  let M : (wordOf D ((Q.reverse ++ [j]) ++ [i])).X :=
    joinOf D (Q.reverse ++ [j]) [i] (B ⊗ₜ[k] w)
  let ha : (Q.reverse ++ [j]) ++ [i] = Q.reverse ++ ([j] ++ [i]) :=
    List.append_assoc Q.reverse [j] [i]
  let hb : (Q.reverse ++ [j]) ++ [i] = (j :: Q).reverse ++ [i] :=
    congrArg (fun p : List I => p ++ [i]) h₁
  have hassoc : changeOf D ha M =
      joinOf D Q.reverse ([j] ++ [i]) (v ⊗ₜ[k] (joinOf D [j] [i] (u ⊗ₜ[k] w))) :=
    join_assoc D Q.reverse [j] [i] v u w
  have hleft : changeOf D hb M =
      joinOf D (j :: Q).reverse [i] (changeOf D h₁ B ⊗ₜ[k] w) :=
    sameRawJoin_changeLeft C (q := [i]) h₁ B w
  calc
    _ = changeOf D hj (changeOf D ha M) :=
      congrArg (fun z : (wordOf D (Q.reverse ++ ([j] ++ [i]))).X =>
        changeOf D hj z) hassoc.symm
    _ = changeOf D (ha.trans hj) M := sameRawChange_comp C ha hj M
    _ = changeOf D (hb.trans h₂) M := rfl
    _ = changeOf D h₂ (changeOf D hb M) := (sameRawChange_comp C hb h₂ M).symm
    _ = _ :=
      congrArg (fun z : (wordOf D ((j :: Q).reverse ++ [i])).X =>
        changeOf D h₂ z) hleft

theorem sameRawHeadTwo_eval (Q : List I) (i j : I)
    (v : (wordOf (dualSimpleLabel ∘ C) Q.reverse).X)
    (f : Dual k (C i).X) (g : Dual k (C j).X)
    (x : (C i).X) (y : (C j).X) (z : (wordOf C Q).X) :
    ((reverseDualWordCarrier C (i :: j :: Q)).symm
      (sameRawBackInsert C i (j :: Q) (sameRawBackInsert C j Q v g) f))
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) =
      (f x * g y) * ((reverseDualWordCarrier C Q).symm v) z := by
  calc
    _ = f x * ((reverseDualWordCarrier C (j :: Q)).symm
          (sameRawBackInsert C j Q v g)) (y ⊗ₜ[k] z) :=
      sameRawBackInsert_eval C i (j :: Q) (sameRawBackInsert C j Q v g) f x (y ⊗ₜ[k] z)
    _ = f x * (g y * ((reverseDualWordCarrier C Q).symm v) z) :=
      congrArg (fun a : k => f x * a) (sameRawBackInsert_eval C j Q v g y z)
    _ = _ := (mul_assoc _ _ _).symm

theorem sameRawTerminalEm_eval_block
    (C : I → Label k J) (Q : List I) (i j : I)
    (v : (wordOf (dualSimpleLabel ∘ C) Q.reverse).X)
    (t : Dual k (C j).X ⊗[k] Dual k (C i).X)
    (b : (C i).X ⊗[k] (C j).X) (z : (wordOf C Q).X) :
    ((reverseDualWordCarrier C (i :: j :: Q)).symm
        (sameRawTerminalEm (dualSimpleLabel ∘ C) Q i j v t))
      (TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X (b ⊗ₜ[k] z)) =
      LeanK6.ColoredSpheres.Braid.Crossing.revDualEval
        (k := k) (C i).X (C j).X t b *
        ((reverseDualWordCarrier C Q).symm v) z := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
      simp only [map_add, LinearMap.add_apply, add_mul, ht, ht']
  | tmul g f =>
      induction b using TensorProduct.inductionOn with
      | add b b' hb hb' =>
          simp only [TensorProduct.add_tmul, map_add, add_mul, hb, hb']
      | tmul x y =>
          have hassoc :
              TensorProduct.assoc k (C i).X (C j).X (wordOf C Q).X
                ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) :=
            TensorProduct.assoc_tmul (R := k) x y z
          rw [hassoc, sameRawTerminalEm_pure_read]
          calc
            _ = (f x * g y) * ((reverseDualWordCarrier C Q).symm v) z :=
              sameRawHeadTwo_eval C Q i j v f g x y z
            _ = _ :=
              congrArg (fun a : k => a * ((reverseDualWordCarrier C Q).symm v) z)
                (LeanK6.ColoredSpheres.Braid.Crossing.revDualEval_tmul
                  (k := k) f g x y).symm

open DiskBraids

section OriginalPrefixRead
variable (C : I → Label k J) (T : Crossing k J)

theorem edge_prefix_join_read (P Q : List I) (i j : I)
    (x : (wordOf C P).X) (y : (wordOf C (i :: j :: Q)).X) :
    changeOf C (exchange_pos P i j Q)
      (edge C T P.length (P ++ i :: j :: Q)
        (joinOf C P (i :: j :: Q) (x ⊗ₜ[k] y))) =
    joinOf C P (j :: i :: Q) (x ⊗ₜ[k] front C T i j Q y) := by
  induction P with
  | nil =>
    change changeOf C (rfl : (j :: i :: Q) = (j :: i :: Q))
        (front C T i j Q (joinOf C [] (i :: j :: Q) (x ⊗ₜ[k] y))) =
      joinOf C [] (j :: i :: Q) (x ⊗ₜ[k] front C T i j Q y)
    rw [change_refl, join_nil, join_nil, map_smul]
  | cons a P ih =>
    change (C a).X ⊗[k] (wordOf C P).X at x
    induction x using TensorProduct.induction_on with
    | zero =>
      simp only [TensorProduct.zero_tmul, map_zero]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [TensorProduct.add_tmul, map_add, hx₁, hx₂]
    | tmul u x =>
      have htag : exchange_pos (a :: P) i j Q =
          congrArg (a :: ·) (exchange_pos P i j Q) := Subsingleton.elim _ _
      rw [htag, join_cons, join_cons]
      change changeOf C (congrArg (a :: ·) (exchange_pos P i j Q))
          (inside C a (edge C T P.length (P ++ i :: j :: Q))
            (u ⊗ₜ[k] joinOf C P (i :: j :: Q) (x ⊗ₜ[k] y))) =
        u ⊗ₜ[k] joinOf C P (j :: i :: Q) (x ⊗ₜ[k] front C T i j Q y)
      rw [inside_apply, change_cons C a (exchange_pos P i j Q), ih]

end OriginalPrefixRead

end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
