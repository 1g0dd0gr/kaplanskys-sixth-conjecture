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

public import LeanK6.Divisibility.TensorProducts.Tensor
public import LeanK6.Divisibility.TensorProducts.Star

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 250000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


namespace Cover
variable {U V W Z : Letter.{0} (times t t) (read be)}
    (S : Cover hb hs he U) (T : Cover hb hs he V) (L : Cover hb hs he W) (P : Cover hb hs he Z)
    {N : ℕ} {Q : Central b hb N} (R : Q.Ribbon hs)

local notation "K" => Local p

section
variable {be}
abbrev left (i : S.I) : Matrix U.V (S.tile i).V K := S.inc i
abbrev right (i : S.I) : Matrix (S.tile i).V U.V K := S.proj i
end

theorem left_tensor (i : S.I) (j : T.I) (x : U.V × V.V) (a : ((S.tile i).join (T.tile j)).V) :
    (S.tensor be hbe T).left (i,j) x a =
      S.left i x.1 (a.1.1,a.2.2) * T.left j x.2 (a.1.2,a.2.1) :=
  mul_perm_entry K (Tile.axis hs he (S.tile i) (T.tile j)).symm (S.inc i ⊗ₖ T.inc j) x a

theorem right_tensor (i : S.I) (j : T.I) (x : U.V × V.V) (a : ((S.tile i).join (T.tile j)).V) :
    (S.tensor be hbe T).right (i,j) a x =
      S.right i (a.1.1,a.2.2) x.1 * T.right j (a.1.2,a.2.1) x.2 :=
  perm_mul_entry K (Tile.axis hs he (S.tile i) (T.tile j)) (S.proj i ⊗ₖ T.proj j) a x

theorem left_star (x : Unit) (a : Unit × Unit) :
    (Cover.star be hbe hb hs he).left () x a = 1 := by
  change perm K unitPair x a = 1
  simp [perm,Subsingleton.elim x (unitPair a)]

theorem right_star (x : Unit) (a : Unit × Unit) :
    (Cover.star be hbe hb hs he).right () a x = 1 := by
  change perm K unitPair.symm a x = 1
  simp [perm, Subsingleton.elim a (unitPair.symm x)]

theorem via_inc {r : WithTop ℝ} {F : Matrix V.V U.V K}
    (j : S.I → T.I) (f : ∀ i, Matrix (T.tile (j i)).V (S.tile i).V K)
    (hf : ∀ i, Admits Q (S.tile i) (T.tile (j i)) r (f i))
    (pass : ∀ i, F * S.left i = T.left (j i) * f i) :
    S.Allows Q T r F := by
  intro i k
  change Admits _ _ _ _ (T.right k * F * S.left i)
  rw [Matrix.mul_assoc, pass i,← Matrix.mul_assoc]
  by_cases h : k = j i
  · subst k
    rw [show T.right (j i) * T.left (j i) = 1 from T.split _,Matrix.one_mul]
    exact hf i
  · rw [show T.right k * T.left (j i) = 0 from T.off _ _ h,Matrix.zero_mul]
    exact Admits.zero

include R in
theorem identity : S.Allows Q S 0 1 :=
  S.via_inc be S (fun i => i) (fun i => (1 : Matrix (S.tile i).V (S.tile i).V K)) (fun _ => Admits.id R _) fun i => by
    rw [Matrix.one_mul, Matrix.mul_one]

theorem paired_perm {A B C D : Type} [DecidableEq C] [DecidableEq D] (a : A ≃ C) (b : B ≃ D) :
    (perm K a ⊗ₖ perm K b) = perm K (Equiv.prodCongr a b) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  simp [perm,ite_and]
  split_ifs <;> rfl

theorem via_perm (e : U.V ≃ V.V) (j : S.I → T.I)
    (l : ∀ i, (S.tile i).L.V ≃ (T.tile (j i)).L.V)
    (r : ∀ i, (S.tile i).R.V ≃ (T.tile (j i)).R.V)
    (hl : ∀ i, Q.Support (S.tile i).l (T.tile (j i)).l (perm K (l i)))
    (hr : ∀ i, Q.Support (S.tile i).r (T.tile (j i)).r (perm K (r i)))
    (pass : ∀ i x a, S.left i (e.symm x) a =
      T.left (j i) x ((l i) a.1,(r i) a.2)) :
    S.Allows Q T 0 (perm K e) := by
  refine S.via_inc be T j (fun i => perm K (l i) ⊗ₖ perm K (r i))
    (fun i => Admits.good (hl i) (hr i)) ?_
  intro i
  ext x a
  rw [paired_perm (l i) (r i),perm_mul_entry,mul_perm_entry]
  exact pass i x a

end Cover
end LeanK6.TraceBounds.External
