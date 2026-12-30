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

public import LeanK6.TensorNorms.WordNorms.Group
public import LeanK6.TensorNorms.FusionNorms.Fan

@[expose] public section

/-!
# Grouping tensor factors in word coordinates in K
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


theorem array_tensor (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {k m : ℕ} (a : Fin k → arrows U.R V.R) (c : Fin m → arrows U.R V.R) :
    Same Q (bend hs ((label u k).tensor (label u m)) ((label v k).tensor (label v m))
      (tower b hb U V k a ⊗ₖ tower b hb U V m c)) (array hs u v (Fin.append a c)) :=
  (Wave.split hQ (label u k) (label v k) (label u m) (label v m)
    _ _ (tower_mem a)).symm.trans (array_append hQ u v a c)

def product (b : Basis ι (Local p) H) (hb : Fits b t)
    {U V W Z : Letter.{0} t (read b)} (f : arrows U.R V.R)
    (g : arrows W.R Z.R) :
    arrows (Letter.tensor b hb (read_valid b hb) U W).R (Letter.tensor b hb (read_valid b hb) V Z).R :=
  ⟨_,arrows.tensor (read_valid b hb) f.property g.property⟩

theorem array_product (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z : Form b hb Λ Z) (f : arrows U.R V.R) (g : arrows W.R Z.R) (k : ℕ) :
    Same Q ((array hs u v (fun _ : Fin k => f)).join (array hs w z (fun _ : Fin k => g)))
      (array hs (u.tensor w) (v.tensor z) (fun _ : Fin k => product b hb f g)) := by
  induction k with
  | zero =>
    exact ((same_unit hQ).join (same_unit hQ)).trans
      ((Wave.left hQ _).trans (same_unit hQ).symm)
  | succ k ih =>
    let a := array hs u v (fun _ : Fin k => f)
    let c := array hs w z (fun _ : Fin k => g)
    let x := bend hs u v f.val
    let y := bend hs w z g.val
    refine ((array_cons hQ u v (fun _ : Fin (k+1) => f)).symm.join
      (array_cons hQ w z (fun _ : Fin (k+1) => g)).symm).trans ?_
    refine (middle hQ x a y c (bend_valid hQ w z g.property)).trans ?_
    refine ((Wave.split hQ u v w z f.val g.val f.property).join ih).trans ?_
    exact array_cons hQ (u.tensor w) (v.tensor z) (fun _ : Fin (k+1) => product b hb f g)

theorem array_tensor_pure (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z : Form b hb Λ Z) (f : arrows U.R V.R) (g : arrows W.R Z.R) (k : ℕ) :
    Same Q (bend hs ((label u k).tensor (label w k)) ((label v k).tensor (label z k))
      (tower b hb U V k (fun _ => f) ⊗ₖ tower b hb W Z k (fun _ => g)))
      (array hs (u.tensor w) (v.tensor z) (fun _ : Fin k => product b hb f g)) :=
  (Wave.split hQ (label u k) (label v k) (label w k) (label z k)
    _ _ (tower_mem _)).symm.trans (array_product hQ u v w z f g k)

end Central.Powering
end LeanK6.Power.Half.Double.Fus
