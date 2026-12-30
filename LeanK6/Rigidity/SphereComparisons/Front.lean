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

public import LeanK6.Rigidity.SphereComparisons.Regroup
public import LeanK6.ColoredSpheres.RibbonOperators.Walk
public import LeanK6.ColoredSpheres.RibbonOperators.Product

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 680000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! # The doubled crossing acts on both sectors of the tensor product -/

open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.TraceBounds.Diagonal LeanK6.PeriodMaps.InvariantIntegral
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
noncomputable section
open DiskBraids
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ}
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A := J)))

theorem regroup_two_cons_read
    (Q : List (Fin n)) (i j : Fin n)
    (x : (letter e i).X) (f : (dualLetter e i).X)
    (y : (letter e j).X) (g : (dualLetter e j).X)
    (z : (word e Q).X) (w : (dualWord e Q).X) :
    wordSectorRegroup e (i :: j :: Q)
      (firstDualRankOne (k := k) (x ⊗ₜ[k] f) ⊗ₜ[k]
        (firstDualRankOne (k := k) (y ⊗ₜ[k] g) ⊗ₜ[k]
          (wordSectorRegroup e Q).symm (z ⊗ₜ[k] w))) =
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) ⊗ₜ[k] (f ⊗ₜ[k] (g ⊗ₜ[k] w)) := by
  let A := firstDualRankOne (k := k) (x ⊗ₜ[k] f)
  let B := firstDualRankOne (k := k) (y ⊗ₜ[k] g) ⊗ₜ[k]
    (wordSectorRegroup e Q).symm (z ⊗ₜ[k] w)
  let K := wordSectorRegroup e (j :: Q)
  have h : K B = (y ⊗ₜ[k] z) ⊗ₜ[k] (g ⊗ₜ[k] w) :=
    wordSectorRegroup_cons_read e j Q y g z w
  change wordSectorRegroup e (i :: j :: Q) (A ⊗ₜ[k] B) = _
  calc
    _ = wordSectorRegroup e (i :: j :: Q) (A ⊗ₜ[k] K.symm (K B)) :=
      congrArg (fun r : (doubleWord e (j :: Q)).X =>
        wordSectorRegroup e (i :: j :: Q) (A ⊗ₜ[k] r))
        (K.symm_apply_apply B).symm
    _ = wordSectorRegroup e (i :: j :: Q)
          (A ⊗ₜ[k] K.symm ((y ⊗ₜ[k] z) ⊗ₜ[k] (g ⊗ₜ[k] w))) :=
      congrArg (fun r : (word e (j :: Q)).X ⊗[k] (dualWord e (j :: Q)).X =>
        wordSectorRegroup e (i :: j :: Q) (A ⊗ₜ[k] K.symm r)) h
    _ = _ := wordSectorRegroup_cons_read e i (j :: Q) x f (y ⊗ₜ[k] z) (g ⊗ₜ[k] w)

theorem doubledFront_regroup_pure
    (Q : List (Fin n)) (i j : Fin n)
    (x : (letter e i).X) (f : (dualLetter e i).X)
    (y : (letter e j).X) (g : (dualLetter e j).X)
    (z : (word e Q).X) (w : (dualWord e Q).X) :
    let Z := firstDualRankOne (k := k) (x ⊗ₜ[k] f) ⊗ₜ[k]
      (firstDualRankOne (k := k) (y ⊗ₜ[k] g) ⊗ₜ[k]
        (wordSectorRegroup e Q).symm (z ⊗ₜ[k] w))
    wordSectorRegroup e (j :: i :: Q)
        (front (diagonal e) (T.doubled hs) i j Q Z) =
      TensorProduct.map (front (letter e) T i j Q).toLinearMap
          (front (dualLetter e) (T.reverse hs) i j Q).toLinearMap
        (wordSectorRegroup e (i :: j :: Q) Z) := by
  dsimp only
  rw [regroup_two_cons_read, TensorProduct.map_tmul]
  -- Only the first two tensorands are crossed.
  rw [front_apply, Crossing.doubled,
    T.product_sum (T.reverse hs) (fun l r =>
      (diagonal e j).act r (firstDualRankOne (k := k) (y ⊗ₜ[k] g)) ⊗ₜ[k]
        ((diagonal e i).act l (firstDualRankOne (k := k) (x ⊗ₜ[k] f)) ⊗ₜ[k]
          (wordSectorRegroup e Q).symm (z ⊗ₜ[k] w)))]

  change _ = (front (letter e) T i j Q (x ⊗ₜ[k] (y ⊗ₜ[k] z))) ⊗ₜ[k]
    (front (dualLetter e) (T.reverse hs) i j Q (f ⊗ₜ[k] (g ⊗ₜ[k] w)))
  rw [front_apply (letter e) T i j Q x y z,
      front_apply (dualLetter e) (T.reverse hs) i j Q f g w]
  rw [TensorProduct.sum_tmul]
  simp only [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [diagonalLetter_rankOne e j _ _ y g,
    diagonalLetter_rankOne e i _ _ x f]
  exact regroup_two_cons_read e Q j i
    ((letter e j).act (T.r s) y) ((dualLetter e j).act ((T.reverse hs).r t) g)
    ((letter e i).act (T.l s) x) ((dualLetter e i).act ((T.reverse hs).l t) f) z w

theorem pure_three_ext
    {A B C D F G X Y Z W : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
    [AddCommGroup F] [Module k F] [AddCommGroup G] [Module k G]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (R : A ⊗[k] B ≃ₗ[k] X) (S : C ⊗[k] D ≃ₗ[k] Y) (K : F ⊗[k] G ≃ₗ[k] Z)
    (f g : X ⊗[k] (Y ⊗[k] Z) →ₗ[k] W)
    (h : ∀ a b c d x y,
      f (R (a ⊗ₜ[k] b) ⊗ₜ[k] (S (c ⊗ₜ[k] d) ⊗ₜ[k] K (x ⊗ₜ[k] y))) =
      g (R (a ⊗ₜ[k] b) ⊗ₜ[k] (S (c ⊗ₜ[k] d) ⊗ₜ[k] K (x ⊗ₜ[k] y)))) :
    f = g := by
  apply TensorProduct.ext_threefold'
  intro r s t
  obtain ⟨u, rfl⟩ := R.surjective r
  obtain ⟨v, rfl⟩ := S.surjective s
  obtain ⟨w, rfl⟩ := K.surjective t
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, TensorProduct.add_tmul, hu, hu']
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hv, hv']
    | tmul c d =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp only [map_add, TensorProduct.tmul_add, hw, hw']
      | tmul x y => exact h a b c d x y

theorem doubledFront_regroup (Q : List (Fin n)) (i j : Fin n)
    (u : (doubleWord e (i :: j :: Q)).X) :
    wordSectorRegroup e (j :: i :: Q)
        (front (diagonal e) (T.doubled hs) i j Q u) =
      TensorProduct.map (front (letter e) T i j Q).toLinearMap
          (front (dualLetter e) (T.reverse hs) i j Q).toLinearMap
        (wordSectorRegroup e (i :: j :: Q) u) := by
  let f := (wordSectorRegroup e (j :: i :: Q)).toLinearMap.comp
    (front (diagonal e) (T.doubled hs) i j Q).toLinearMap
  let g := (TensorProduct.map (front (letter e) T i j Q).toLinearMap
    (front (dualLetter e) (T.reverse hs) i j Q).toLinearMap).comp
      (wordSectorRegroup e (i :: j :: Q)).toLinearMap
  have h : f = g := pure_three_ext
    (firstDualRankOne (k := k) (V := (letter e i).X))
    (firstDualRankOne (k := k) (V := (letter e j).X))
    (wordSectorRegroup e Q).symm f g
    (doubledFront_regroup_pure e T hs Q i j)
  exact LinearMap.congr_fun h u

theorem shuffle_tail
    {A B X Y X' Y' : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (f : X ≃ₗ[k] X') (g : Y ≃ₗ[k] Y') (a : A ⊗[k] B) (v : X ⊗[k] Y) :
    TensorProduct.tensorTensorTensorComm k A B X' Y'
        (a ⊗ₜ[k] TensorProduct.map f.toLinearMap g.toLinearMap v) =
      TensorProduct.map (f.lTensor A).toLinearMap (g.lTensor B).toLinearMap
        (TensorProduct.tensorTensorTensorComm k A B X Y (a ⊗ₜ[k] v)) := by
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  | tmul a b =>
    induction v using TensorProduct.inductionOn with
    | add v v' hv hv' => simp only [map_add, TensorProduct.tmul_add, hv, hv']
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
      rfl

theorem regroup_cons_tmul (a : Fin n) (p : List (Fin n))
    (x : (diagonal e a).X) (y : (doubleWord e p).X) :
    wordSectorRegroup e (a :: p) (x ⊗ₜ[k] y) =
      TensorProduct.tensorTensorTensorComm k (letter e a).X (dualLetter e a).X
        (word e p).X (dualWord e p).X
        ((firstDualRankOne (k := k) (V := (letter e a).X)).symm x ⊗ₜ[k]
          wordSectorRegroup e p y) := by
  rfl

theorem regroup_push {p q : List (Fin n)}
    (a : Fin n)
    (u : (doubleWord e p).X ≃ₗ[k] (doubleWord e q).X)
    (f : (word e p).X ≃ₗ[k] (word e q).X)
    (g : (dualWord e p).X ≃ₗ[k] (dualWord e q).X)
    (h : ∀ y, wordSectorRegroup e q (u y) =
      TensorProduct.map f.toLinearMap g.toLinearMap (wordSectorRegroup e p y))
    (w : (doubleWord e (a :: p)).X) :
    wordSectorRegroup e (a :: q) (inside (diagonal e) a u w) =
      TensorProduct.map (inside (letter e) a f).toLinearMap
        (inside (dualLetter e) a g).toLinearMap
        (wordSectorRegroup e (a :: p) w) := by
  change (diagonal e a).X ⊗[k] (doubleWord e p).X at w
  induction w using TensorProduct.inductionOn with
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul x y =>
    rw [inside_apply, regroup_cons_tmul, h, regroup_cons_tmul]
    exact shuffle_tail f g _ _

theorem map_refl {A B : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (x : A ⊗[k] B) :
    x = TensorProduct.map (LinearEquiv.refl k A).toLinearMap
      (LinearEquiv.refl k B).toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, ← hx, ← hy]
  | tmul => rfl

/-- Every edge, with the same index in the doubled, ordinary and dual words. -/
theorem doubledEdge_regroup (l : ℕ) (p : List (Fin n)) (u : (doubleWord e p).X) :
    wordSectorRegroup e (exchange l p) (edge (diagonal e) (T.doubled hs) l p u) =
      TensorProduct.map (edge (letter e) T l p).toLinearMap
        (edge (dualLetter e) (T.reverse hs) l p).toLinearMap
        (wordSectorRegroup e p u) := by
  induction l generalizing p with
  | zero =>
    match p with
    | [] => exact map_refl (wordSectorRegroup e [] u)
    | [a] => exact map_refl (wordSectorRegroup e [a] u)
    | i :: j :: Q => exact doubledFront_regroup e T hs Q i j u
  | succ l ih =>
    cases p with
    | nil => exact map_refl (wordSectorRegroup e [] u)
    | cons a p =>
      exact regroup_push e a (edge (diagonal e) (T.doubled hs) l p)
        (edge (letter e) T l p) (edge (dualLetter e) (T.reverse hs) l p) (ih p) u

theorem regroup_change {p q : List (Fin n)} (h : p = q) (u : (doubleWord e p).X) :
    wordSectorRegroup e q (changeOf (diagonal e) h u) =
      TensorProduct.map (changeOf (letter e) h).toLinearMap
        (changeOf (dualLetter e) h).toLinearMap
        (wordSectorRegroup e p u) := by
  subst q
  exact map_refl (wordSectorRegroup e p u)

end
end LeanK6.ColoredSpheres.Braid.RibbonOperators
