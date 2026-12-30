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

public import LeanK6.Rigidity.SphereComparisons.Tagged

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

theorem sameTaggedEdge_cons_tmul
    (C : I → Label k J) (T : Crossing k J) (a : I)
    (P Q : List I) (i j : I) (x : (C a).X)
    (u : (wordOf C (P ++ i :: j :: Q)).X) :
    literalTaggedEdge C T (a :: P) Q i j (x ⊗ₜ[k] u) =
      x ⊗ₜ[k] literalTaggedEdge C T P Q i j u := by
  let h := exchange_pos P i j Q
  have hh : exchange_pos (a :: P) i j Q = congrArg (a :: ·) h :=
    Subsingleton.elim _ _
  unfold literalTaggedEdge
  simp only [LinearEquiv.trans_apply]
  rw [hh]
  change changeOf C (congrArg (a :: ·) h)
      (inside C a (edge C T P.length (P ++ i :: j :: Q)) (x ⊗ₜ[k] u)) = _
  rw [inside_apply, change_cons]

theorem sameTaggedEdge_cons_symm_tmul
    (C : I → Label k J) (T : Crossing k J) (a : I)
    (P Q : List I) (i j : I) (x : (C a).X)
    (u : (wordOf C (P ++ j :: i :: Q)).X) :
    (literalTaggedEdge C T (a :: P) Q i j).symm (x ⊗ₜ[k] u) =
      x ⊗ₜ[k] (literalTaggedEdge C T P Q i j).symm u := by
  apply (literalTaggedEdge C T (a :: P) Q i j).injective
  rw [LinearEquiv.apply_symm_apply, sameTaggedEdge_cons_tmul, LinearEquiv.apply_symm_apply]

theorem sameTaggedJoin_cons_cast (C : I → Label k J)
    (a : I) (p S : List I) {q : List I} (h : p ++ S = q)
    (x : (C a).X) (u : (wordOf C p).X) (w : (wordOf C S).X) :
    changeOf C (congrArg (a :: ·) h)
      (joinOf C (a :: p) S ((x ⊗ₜ[k] u) ⊗ₜ[k] w)) =
      x ⊗ₜ[k] changeOf C h (joinOf C p S (u ⊗ₜ[k] w)) := by
  calc
    _ = changeOf C (congrArg (a :: ·) h) (x ⊗ₜ[k] joinOf C p S (u ⊗ₜ[k] w)) :=
      congrArg (fun z : (wordOf C ((a :: p) ++ S)).X =>
        changeOf C (congrArg (a :: ·) h) z) (join_cons C a p S x u w)
    _ = _ := change_cons C a h x (joinOf C p S (u ⊗ₜ[k] w))

theorem sameTaggedEdge_joinSuffix
    (C : I → Label k J) (T : Crossing k J)
    (P L S : List I) (i j : I)
    (u : (wordOf C (P ++ i :: j :: L)).X) (w : (wordOf C S).X) :
    let tIn : (P ++ i :: j :: L) ++ S = P ++ i :: j :: (L ++ S) :=
      List.append_assoc P (i :: j :: L) S
    let tOut : (P ++ j :: i :: L) ++ S = P ++ j :: i :: (L ++ S) :=
      List.append_assoc P (j :: i :: L) S
    literalTaggedEdge C T P (L ++ S) i j
      (changeOf C tIn (joinOf C (P ++ i :: j :: L) S (u ⊗ₜ[k] w))) =
      changeOf C tOut (joinOf C (P ++ j :: i :: L) S
        (literalTaggedEdge C T P L i j u ⊗ₜ[k] w)) := by
  induction P with
  | nil =>
    exact sameTaggedFront_joinSuffix C T i j L S u w
  | cons a P ih =>
    change (C a).X ⊗[k] (wordOf C (P ++ i :: j :: L)).X at u
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
    | tmul x u =>
      let p := P ++ i :: j :: L
      let q := P ++ j :: i :: L
      let h₁ : p ++ S = P ++ i :: j :: (L ++ S) := List.append_assoc P (i :: j :: L) S
      let h₂ : q ++ S = P ++ j :: i :: (L ++ S) := List.append_assoc P (j :: i :: L) S
      let A := literalTaggedEdge C T P (L ++ S) i j
      let U := literalTaggedEdge C T P L i j u
      change literalTaggedEdge C T (a :: P) (L ++ S) i j
        (changeOf C (congrArg (a :: ·) h₁)
          (joinOf C (a :: p) S ((x ⊗ₜ[k] u) ⊗ₜ[k] w))) =
        changeOf C (congrArg (a :: ·) h₂)
          (joinOf C (a :: q) S
            (literalTaggedEdge C T (a :: P) L i j (x ⊗ₜ[k] u) ⊗ₜ[k] w))
      calc
        _ = literalTaggedEdge C T (a :: P) (L ++ S) i j
              (x ⊗ₜ[k] changeOf C h₁ (joinOf C p S (u ⊗ₜ[k] w))) :=
          congrArg (literalTaggedEdge C T (a :: P) (L ++ S) i j)
            (sameTaggedJoin_cons_cast C a p S h₁ x u w)
        _ = x ⊗ₜ[k] A (changeOf C h₁ (joinOf C p S (u ⊗ₜ[k] w))) :=
          sameTaggedEdge_cons_tmul C T a P (L ++ S) i j x _
        _ = x ⊗ₜ[k] changeOf C h₂ (joinOf C q S (U ⊗ₜ[k] w)) :=
          congrArg (fun z : (wordOf C (P ++ j :: i :: (L ++ S))).X => x ⊗ₜ[k] z) (ih u)
        _ = changeOf C (congrArg (a :: ·) h₂)
              (joinOf C (a :: q) S ((x ⊗ₜ[k] U) ⊗ₜ[k] w)) :=
          (sameTaggedJoin_cons_cast C a q S h₂ x U w).symm
        _ = _ :=
          congrArg (fun z : (wordOf C (a :: q)).X =>
            changeOf C (congrArg (a :: ·) h₂) (joinOf C (a :: q) S (z ⊗ₜ[k] w)))
            (sameTaggedEdge_cons_tmul C T a P L i j x u).symm

theorem sameTaggedEdge_retag_tail
    (D : I → Label k J) (T' : Crossing k J)
    (B : List I) (i j : I) {L L' : List I} (h : L = L')
    (u : (wordOf D (B ++ i :: j :: L)).X) :
    literalTaggedEdge D T' B L' i j
      (changeOf D (congrArg (fun l => B ++ i :: j :: l) h) u) =
    changeOf D (congrArg (fun l => B ++ j :: i :: l) h)
      (literalTaggedEdge D T' B L i j u) := by
  subst L'
  rfl

theorem sameRawReverseSuffix_actual
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j a : I)
    (v : (wordOf (dualSimpleLabel ∘ C) (P ++ i :: j :: Q).reverse).X)
    (f : Dual k (C a).X) :
    literalTaggedReverseEdge (dualSimpleLabel ∘ C) T hs (a :: P) Q i j
      (sameRawBackInsert C a (P ++ i :: j :: Q) v f) =
    sameRawBackInsert C a (P ++ j :: i :: Q)
      (literalTaggedReverseEdge (dualSimpleLabel ∘ C) T hs P Q i j v) f := by
  let D := dualSimpleLabel ∘ C
  let B := Q.reverse
  let L := P.reverse
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let hpin := literalReverseExchangeLeft P Q i j
  let hqout := literalReverseExchangeLeft P Q j i
  let hpA := literalReverseExchangeLeft (a :: P) Q i j
  let hqA := literalReverseExchangeLeft (a :: P) Q j i
  let hpcons := (List.reverse_cons (a := a) (as := p)).symm
  let hqcons := (List.reverse_cons (a := a) (as := q)).symm
  let ht : L ++ [a] = (a :: P).reverse := (List.reverse_cons (a := a) (as := P)).symm
  let ai : (B ++ j :: i :: L) ++ [a] = B ++ j :: i :: (L ++ [a]) :=
    List.append_assoc B (j :: i :: L) [a]
  let ao : (B ++ i :: j :: L) ++ [a] = B ++ i :: j :: (L ++ [a]) :=
    List.append_assoc B (i :: j :: L) [a]
  let ti := congrArg (fun l => B ++ j :: i :: l) ht
  let tOut := congrArg (fun l => B ++ i :: j :: l) ht
  let w := (TensorProduct.rid k (Dual k (C a).X)).symm f
  let R₀ := literalTaggedReverseEdge D T hs P Q i j
  have transport {r s u u' t : List I} (e : r = s)
      (h₀ : r ++ [a] = u) (h₁ : u = t) (h₂ : s ++ [a] = u') (h₃ : u' = t)
      (z : (wordOf D r).X) :
      changeOf D h₁ (changeOf D h₀ (joinOf D r [a] (z ⊗ₜ[k] w))) =
        changeOf D h₃ (changeOf D h₂
          (joinOf D s [a] (changeOf D e z ⊗ₜ[k] w))) := by
    let m := congrArg (fun l : List I => l ++ [a]) e
    let z₀ := joinOf D r [a] (z ⊗ₜ[k] w)
    have hcast : changeOf D m z₀ = joinOf D s [a] (changeOf D e z ⊗ₜ[k] w) :=
      sameRawJoin_changeLeft C (q := [a]) e z w
    calc
      _ = changeOf D (h₀.trans h₁) z₀ := sameRawChange_comp C h₀ h₁ z₀
      _ = changeOf D (m.trans (h₂.trans h₃)) z₀ := rfl
      _ = changeOf D (h₂.trans h₃) (changeOf D m z₀) :=
        (sameRawChange_comp C m (h₂.trans h₃) z₀).symm
      _ = changeOf D h₃ (changeOf D h₂ (changeOf D m z₀)) :=
        (sameRawChange_comp C h₂ h₃ (changeOf D m z₀)).symm
      _ = _ := congrArg (fun y : (wordOf D (s ++ [a])).X =>
        changeOf D h₃ (changeOf D h₂ y)) hcast
  have hin :
      changeOf D hpA (sameRawBackInsert C a p v f) =
        changeOf D ti (changeOf D ai
          (joinOf D (B ++ j :: i :: L) [a] (changeOf D hpin v ⊗ₜ[k] w))) := by
    change changeOf D hpA (changeOf D hpcons (joinOf D p.reverse [a] (v ⊗ₜ[k] w))) = _
    exact transport hpin hpcons hpA ai ti v
  have hout :
      changeOf D hqA (sameRawBackInsert C a q (R₀ v) f) =
        changeOf D tOut (changeOf D ao
          (joinOf D (B ++ i :: j :: L) [a]
            (literalTaggedEdge D (T.reverse hs) B L j i
              (changeOf D hpin v) ⊗ₜ[k] w))) := by
    have hread :
        changeOf D hqout (R₀ v) =
          literalTaggedEdge D (T.reverse hs) B L j i (changeOf D hpin v) := by
      change changeOf D hqout (changeOf D hqout.symm
        (literalTaggedEdge D (T.reverse hs) B L j i (changeOf D hpin v))) = _
      exact sameRawReverseTag_cancel D hqout _
    rw [← hread]
    change changeOf D hqA (changeOf D hqcons (joinOf D q.reverse [a] (R₀ v ⊗ₜ[k] w))) = _
    exact transport hqout hqcons hqA ao tOut (R₀ v)
  apply (changeOf D hqA).injective
  change changeOf D hqA (changeOf D hqA.symm
    (literalTaggedEdge D (T.reverse hs) B (a :: P).reverse j i
      (changeOf D hpA (sameRawBackInsert C a p v f)))) = _
  rw [sameRawReverseTag_cancel, hin, hout]
  rw [sameTaggedEdge_retag_tail D (T.reverse hs) B j i ht
    (changeOf D ai (joinOf D (B ++ j :: i :: L) [a] (changeOf D hpin v ⊗ₜ[k] w)))]
  exact congrArg (fun z : (wordOf D (B ++ i :: j :: (L ++ [a]))).X =>
    changeOf D tOut z)
    (sameTaggedEdge_joinSuffix D (T.reverse hs) B L [a] j i (changeOf D hpin v) w)

theorem sameRawGeneratorCovariance_cons
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j a : I)
    (ih : SameRawGeneratorCovariance C T hs P Q i j) :
    SameRawGeneratorCovariance C T hs (a :: P) Q i j := by
  let D := dualSimpleLabel ∘ C
  let p := P ++ i :: j :: Q
  let q := P ++ j :: i :: Q
  let K := reverseDualWordCarrier C
  let Jt := (joinOf D p.reverse [a]).trans
    (changeOf D (List.reverse_cons (a := a) (as := p)).symm)
  intro u
  obtain ⟨w, rfl⟩ := Jt.surjective u
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' =>
      simp only [map_add, LinearMap.add_comp, hw, hw']
  | tmul v b =>
      obtain ⟨f, rfl⟩ := ((TensorProduct.rid k (Dual k (C a).X)).symm).surjective b
      apply TensorProduct.ext'
      intro x y
      change ((K (a :: q)).symm
          (literalTaggedReverseEdge D T hs (a :: P) Q i j
            (sameRawBackInsert C a p v f))) (x ⊗ₜ[k] y) =
        ((K (a :: p)).symm (sameRawBackInsert C a p v f))
          ((literalTaggedEdge C T (a :: P) Q i j).symm (x ⊗ₜ[k] y))
      rw [sameRawReverseSuffix_actual C T hs P Q i j a v f,
        sameTaggedEdge_cons_symm_tmul C T a P Q i j x y]
      let R := literalTaggedReverseEdge D T hs P Q i j
      let E := literalTaggedEdge C T P Q i j
      have hi : ((K q).symm (R v)) y = ((K p).symm v) (E.symm y) :=
        LinearMap.congr_fun (ih v) y
      calc
        _ = f x * ((K q).symm (R v)) y := sameRawBackInsert_eval C a q (R v) f x y
        _ = f x * ((K p).symm v) (E.symm y) := congrArg (fun r : k => f x * r) hi
        _ = _ := (sameRawBackInsert_eval C a p v f x (E.symm y)).symm

theorem sameRawGeneratorCovariance_actual
    (C : I → Label k J) (T : Crossing k J)
    (hs : Function.Involutive (antipode k (A := J)))
    (P Q : List I) (i j : I) : SameRawGeneratorCovariance C T hs P Q i j := by
  induction P with
  | nil => exact sameRawGeneratorCovariance_emptyPrefix C T hs Q i j
  | cons a P ih => exact sameRawGeneratorCovariance_cons C T hs P Q i j a ih
end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
