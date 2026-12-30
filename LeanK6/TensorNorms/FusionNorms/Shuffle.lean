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

public import LeanK6.TensorNorms.WordNorms.Shuffle
public import LeanK6.TensorNorms.FusionNorms.Bend
public import LeanK6.TensorNorms.FusionNorms.Roll

@[expose] public section

/-!
# Permuting and separating blocks in a word in K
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


theorem perm_left {Y T : Type} [DecidableEq T]
    (X : Type) [DecidableEq X] (e : Y ≃ T) :
    perm (Local p) (Equiv.prodCongr (Equiv.refl X) e) =
      ((1:Matrix X X (Local p)) ⊗ₖ perm (Local p) e) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [perm,Matrix.one_apply,ite_and]
  split_ifs <;> rfl

theorem perm_right {Y T : Type} [DecidableEq T]
    (e : Y ≃ T) (X : Type) [DecidableEq X] :
    perm (Local p) (Equiv.prodCongr e (Equiv.refl X)) =
      (perm (Local p) e ⊗ₖ (1:Matrix X X (Local p))) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [perm,Matrix.one_apply,ite_and]
  split_ifs <;> rfl

def before (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) (A : Wave b hb Λ) :
    Wave b hb Λ :=
  ⟨_,u.tensor (v.tensor A.label),Matrix.of fun (i : U.V × V.V × A.obj.V) _ =>
    f i.2.1 i.1 * A.vec i.2.2 ()⟩

def after (u : Form b hb Λ U) (v : Form b hb Λ V) (f : Matrix V.V U.V (Local p)) (A : Wave b hb Λ) :
    Wave b hb Λ :=
  ⟨_,u.tensor (A.label.tensor v),Matrix.of fun (i : U.V × A.obj.V × V.V) _ =>
    A.vec i.2.1 () * f i.2.2 i.1⟩

theorem roll_inside (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (f : Matrix V.V U.V (Local p)) (A : Wave b hb Λ) (hA : A.Valid) :
    Same Q (before u v f A) (after u v f A) := by
  let M := ((1:Matrix U.V U.V (Local p)) ⊗ₖ cross V.A A.obj.R)
  let N := ((1:Matrix U.V U.V (Local p)) ⊗ₖ inverseCross V.A A.obj.R (antipode (read b)))
  let x : Matrix (U.V × V.V × A.obj.V) Unit (Local p) := (before u v f A).vec
  let y : Matrix (U.V × A.obj.V × V.V) Unit (Local p) := (after u v f A).vec
  have inv : N*M = 1 := by
    unfold N M
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,
      inverse_left _ _ (read_reverse b hb hs),Matrix.one_kronecker_one]
  have he : M*x = y := by
    ext ⟨i,j,k⟩ _
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [M,Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero]
    exact roll V hA (fun r => f r i) j k
  refine ⟨⟨_,(hQ.ident u).tensor (hQ.braid v A.label),he⟩,
    ⟨_,(hQ.ident u).tensor (hQ.unbraid v A.label),?_⟩⟩
  change N*y = x
  rw [← he,← Matrix.mul_assoc,inv,Matrix.one_mul]

theorem split (hQ : Q.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (w : Form b hb Λ W) (z : Form b hb Λ Z)
    (f : Matrix V.V U.V (Local p)) (g : Matrix Z.V W.V (Local p))
    (hf : f ∈ arrows U.R V.R) :
    Same Q ((bend hs u v f).join (bend hs w z g))
      (bend hs (u.tensor w) (v.tensor z) (f ⊗ₖ g)) := by
  let A := bend hs u v f
  let B := bend hs w z g
  let x := u.dual hs
  let y := w.dual hs
  let C : Wave b hb Λ :=
    ⟨_,y.tensor (x.tensor (v.tensor z)),Matrix.of fun (i : W.V × U.V × V.V × Z.V) _ =>
      f i.2.2.1 i.2.1 * g i.2.2.2 i.1⟩
  let D : Wave b hb Λ :=
    ⟨_,(y.tensor x).tensor (v.tensor z),Matrix.of fun (i : (W.V × U.V) × V.V × Z.V) _ =>
      f i.2.1 i.1.2 * g i.2.2 i.1.1⟩
  have hA : A.Valid := bend_valid hQ u v hf
  refine (swap hQ B A hA).symm.trans ?_
  refine (same_perm (B.join A) (before y z g A) (Equiv.prodAssoc W.V Z.V A.obj.V)
    (hQ.assoc y z A.label) (fun _ => rfl)).trans ?_
  refine (roll_inside hQ y z g A hA).trans ?_
  let e := Equiv.prodAssoc U.V V.V Z.V
  refine (same_perm (after y z g A) C (Equiv.prodCongr (Equiv.refl W.V) e)
    ?_ (fun _ => rfl)).trans ?_
  · have h := hQ.assoc x v z
    exact ⟨(perm_left (p := p) W.V e).symm ▸ ((hQ.ident y).tensor h.1),
      (perm_left (p := p) W.V e.symm).symm ▸ ((hQ.ident y).tensor h.2)⟩
  refine (same_perm D C (Equiv.prodAssoc W.V U.V (V.V × Z.V))
    (hQ.assoc y x (v.tensor z)) (fun _ => rfl)).symm.trans ?_
  let r := Equiv.prodComm U.V W.V
  refine (same_perm _ D (Equiv.prodCongr r (Equiv.refl (V.V × Z.V))) ?_ (fun _ => rfl)).symm
  have h := hQ.reverse u w
  exact ⟨(perm_right (p := p) r (V.V × Z.V)).symm ▸ (h.1.tensor (hQ.ident (v.tensor z))),
    (perm_right (p := p) r.symm (V.V × Z.V)).symm ▸ (h.2.tensor (hQ.ident (v.tensor z)))⟩

end Central.Wave
end LeanK6.Power.Half.Double.Fus
