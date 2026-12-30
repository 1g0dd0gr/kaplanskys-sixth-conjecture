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

public import LeanK6.TensorNorms.WordNorms.Bend
public import LeanK6.TensorNorms.FusionNorms.Wave

@[expose] public section

/-!
# Bending and unbending intertwiners in K
-/


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double.Fus
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central.Wave
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def bent (f : Matrix Y X (Local p)) : Matrix (X × Y) Unit (Local p) :=
  Matrix.of fun a _ => f a.2 a.1

theorem bent_eq (f : Matrix Y X (Local p)) :
    bent f = ((1 : Matrix X X (Local p)) ⊗ₖ f) * Duality.cup (Local p) X := by
  ext ⟨i,j⟩ _
  simp [bent,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Duality.cap,Duality.cup]

def trim (p : ℕ) [Fact p.Prime] (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    Matrix Y (X × X × Y) (Local p) :=
  Matrix.of fun y a => if a.1 = a.2.1 ∧ a.2.2 = y then 1 else 0

theorem trim_eq :
    trim p X Y = perm (Local p) (Equiv.punitProd Y) *
      ((Duality.cap (Local p) X ⊗ₖ (1 : Matrix Y Y (Local p))) *
        perm (Local p) (Equiv.prodAssoc X X Y).symm) := by
  ext y ⟨x,x',y'⟩
  by_cases hy : y = y' <;> simp [hy,trim,perm,Duality.cap,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_prod_type,eq_comm,
    ite_and]

theorem unbend (f : Matrix Y X (Local p)) :
    f = trim p X Y * (((1 : Matrix X X (Local p)) ⊗ₖ bent f) *
      perm (Local p) (Equiv.prodPUnit X).symm) := by
  ext y x
  simp [trim,bent,perm,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_prod_type,ite_and]

end

def bend (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) : Wave b hb Λ :=
  ⟨_,(u.dual hs).tensor v,bent f⟩

theorem bend_valid (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    {f : Matrix V.V U.V (Local p)} (hf : f ∈ arrows U.R V.R) :
    (bend hs u v f).Valid := by
  unfold Valid bend
  dsimp only
  rw [bent_eq]
  exact arrows.comp
    (arrows.tensor (read_valid b hb) (𝓚.arr (hQ.ident (u.dual hs)).maps) hf)
    (𝓚.arr (hQ.cup u).maps)

theorem trim_support (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Q.Support (u.tensor ((u.dual hs).tensor v)) v (trim p U.V V.V) := by
  rw [trim_eq]
  exact (hQ.lunit v).1.comp (((hQ.cap u).tensor (hQ.ident v)).comp
    (hQ.assoc u (u.dual hs) v).2)

theorem same_unit (hQ : Q.Ribbon hs) :
    Same Q (bend hs (.unit : Form b hb Λ _) .unit (1 : Matrix Unit Unit (Local p))) (unit b hb Λ) := by
  have h1 := ((hQ.dunit.1.tensor (hQ.ident .unit)))
  have h2 := ((hQ.dunit.2.tensor (hQ.ident .unit)))
  let E := unit b hb Λ
  refine Same.trans (B := E.join E) ?_ (left hQ E)
  refine ⟨⟨_,h1,?_⟩,⟨_,h2,?_⟩⟩ <;> ext ⟨i,j⟩ k <;>
    cases i <;> cases j <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,join,E,unit,bend,bent,
      Letter.empty,Letter.tensor,LeanK6.Flag.TensorSlots.State.contra]

end Central.Wave
end LeanK6.Power.Half.Double.Fus
