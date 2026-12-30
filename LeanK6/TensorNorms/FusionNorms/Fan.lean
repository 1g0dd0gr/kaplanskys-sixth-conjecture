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

public import LeanK6.TensorNorms.WordNorms.Fan
public import LeanK6.TensorNorms.FusionNorms.Total
public import LeanK6.TensorNorms.FusionNorms.Shuffle

@[expose] public section

/-!
# Expansion and permutation of word coordinates in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker


namespace Central.Powering
open Wave
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


def fan (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (u : Form b hb Λ U) (v : Form b hb Λ V) : List (arrows U.R V.R) → Wave b hb Λ
  | [] => unit b hb Λ
  | a :: l => (bend hs u v a.val).join (fan hs u v l)

def array (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (u : Form b hb Λ U) (v : Form b hb Λ V) {k : ℕ} (a : Fin k → arrows U.R V.R) : Wave b hb Λ :=
  bend hs (label u k) (label v k) (tower b hb U V k a)

theorem array_cons (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {k : ℕ} (a : Fin (k+1) → arrows U.R V.R) :
    Same Q ((bend hs u v (a 0).val).join (array hs u v (Fin.tail a))) (array hs u v a) :=
  Wave.split hQ u v (label u k) (label v k) _ _ (a 0).property

theorem fan_array (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {k : ℕ} (a : Fin k → arrows U.R V.R) :
    Same Q (fan hs u v (List.ofFn a)) (array hs u v a) := by
  induction k with
  | zero => exact (same_unit hQ).symm
  | succ k ih =>
    rw [List.ofFn_succ]
    exact ((Same.refl hQ _).join (ih (Fin.tail a))).trans (array_cons hQ u v a)

theorem fan_append (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (l r : List (arrows U.R V.R)) :
    Same Q ((fan hs u v l).join (fan hs u v r)) (fan hs u v (l ++ r)) := by
  induction l with
  | nil => exact left hQ _
  | cons a l ih =>
    exact (Wave.assoc hQ (bend hs u v a.val) (fan hs u v l) _).trans
      ((Same.refl hQ _).join ih)

theorem fan_permute (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {l r : List (arrows U.R V.R)} (e : List.Perm l r) :
    Same Q (fan hs u v l) (fan hs u v r) := by
  induction e with
  | nil => exact Same.refl hQ _
  | cons a _ ih => exact (Same.refl hQ (bend hs u v a.val)).join ih
  | swap a c l =>
    let x := bend hs u v a.val
    let y := bend hs u v c.val
    let t := fan hs u v l
    exact (Wave.assoc hQ y x t).symm.trans
      (((Wave.swap hQ y x (bend_valid hQ u v a.property)).join (Same.refl hQ t)).trans
        (Wave.assoc hQ x y t))
  | trans _ _ ih ih' => exact ih.trans ih'

theorem array_perm (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {k : ℕ} (a : Fin k → arrows U.R V.R) (π : Equiv.Perm (Fin k)) :
    Same Q (array hs u v (a ∘ π)) (array hs u v a) :=
  (fan_array hQ u v _).symm.trans ((fan_permute hQ u v (π.ofFn_comp_perm a)).trans
    (fan_array hQ u v _))

theorem array_append (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {k m : ℕ} (a : Fin k → arrows U.R V.R) (c : Fin m → arrows U.R V.R) :
    Same Q ((array hs u v a).join (array hs u v c)) (array hs u v (Fin.append a c)) := by
  refine ((fan_array hQ u v a).symm.join (fan_array hQ u v c).symm).trans ?_
  refine (fan_append hQ u v _ _).trans ?_
  rw [← List.ofFn_fin_append]
  exact fan_array hQ u v _

end Central.Powering
end LeanK6.Power.Half.Double.Fus
