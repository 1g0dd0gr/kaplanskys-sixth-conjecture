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

public import LeanK6.TensorNorms.WordNorms.Wave
public import LeanK6.TensorNorms.FusionNorms.Central

@[expose] public section

/-!
# Structural maps between words with distinguished vectors in K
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

namespace Central
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {Sm : Type}
    {Λ : Labels Sm (Letter.{0} t (read b))} [Fintype Sm] [DecidableEq Sm] {𝓚 : Homs b hb Λ} {N : ℕ}
    {Q : Central 𝓚 N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


theorem Support.comp {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W}
    {f : Matrix V.V U.V (Local p)} {g : Matrix W.V V.V (Local p)}
    (hg : Q.Support v w g) (hf : Q.Support u v f) : Q.Support u w (g*f) := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨d,hd⟩ := hf
  exact ⟨𝓚.comp a d,(add_nonneg ha hd).trans (Q.comp u v w ⟨_,a⟩ ⟨_,d⟩)⟩

theorem Support.tensor {u : Form b hb Λ U} {v : Form b hb Λ V}
    {w : Form b hb Λ W} {z : Form b hb Λ Z} {f : Matrix V.V U.V (Local p)} {g : Matrix Z.V W.V (Local p)}
    (hf : Q.Support u v f) (hg : Q.Support w z g) :
    Q.Support (u.tensor w) (v.tensor z) (f ⊗ₖ g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨𝓚.tensor a d,(add_nonneg ha hd).trans (Q.tensor u v w z ⟨_,a⟩ ⟨_,d⟩)⟩

structure Wave (b : Basis ι (Local p) H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Letter.{0} t (read b))) where
  obj : Letter.{0} t (read b)
  label : Form b hb Λ obj
  vec : Matrix obj.V Unit (Local p)

namespace Wave

variable {A B C D : Wave b hb Λ}

def Valid (A : Wave b hb Λ) : Prop :=
  A.vec ∈ arrows (Letter.empty b hb (read_valid b hb)).R A.obj.R

def Move (Q : Central 𝓚 N) (A B : Wave b hb Λ) : Prop :=
  ∃ m : Matrix B.obj.V A.obj.V (Local p), Q.Support A.label B.label m ∧ m*A.vec = B.vec

structure Same (Q : Central 𝓚 N) (A B : Wave b hb Λ) : Prop where
  forth : Move Q A B
  back : Move Q B A

def unit (b : Basis ι (Local p) H) (hb : Fits b t) {Sm : Type}
    (Λ : Labels Sm (Letter.{0} t (read b))) : Wave b hb Λ :=
  ⟨_,.unit,(1 : Matrix Unit Unit (Local p))⟩

def join (A B : Wave b hb Λ) : Wave b hb Λ :=
  ⟨_,A.label.tensor B.label,Matrix.of fun (i : A.obj.V × B.obj.V) _ => A.vec i.1 () * B.vec i.2 ()⟩

theorem unit_valid : (unit b hb Λ).Valid := arrows.ident _

theorem Move.trans (f : Move Q A B) (g : Move Q B C) : Move Q A C := by
  obtain ⟨a,ha,ea⟩ := f
  obtain ⟨c,hc,ec⟩ := g
  exact ⟨_,hc.comp ha,by erw [Matrix.mul_assoc,ea,ec]⟩

theorem Move.refl (hQ : Q.Ribbon hs) (A : Wave b hb Λ) : Move Q A A :=
  ⟨_,hQ.ident A.label,Matrix.one_mul _⟩

theorem Same.trans (f : Same Q A B) (g : Same Q B C) : Same Q A C :=
  ⟨f.forth.trans g.forth,g.back.trans f.back⟩

theorem Same.refl (hQ : Q.Ribbon hs) (A : Wave b hb Λ) : Same Q A A :=
  ⟨Move.refl hQ A,Move.refl hQ A⟩

theorem Same.symm (f : Same Q A B) : Same Q B A := ⟨f.back,f.forth⟩

theorem Move.join (f : Move Q A B) (g : Move Q C D) : Move Q (A.join C) (B.join D) := by
  obtain ⟨a,ha,ea⟩ := f
  obtain ⟨c,hc,ec⟩ := g
  refine ⟨_,ha.tensor hc,?_⟩
  ext ⟨i,j⟩ s
  change (∑ k : A.obj.V × C.obj.V, (a ⊗ₖ c) (i,j) k * (A.vec k.1 () * C.vec k.2 ())) =
    B.vec i () * D.vec j ()
  rw [← ea,← ec]
  simp only [Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type]
  erw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem Same.join (f : Same Q A B) (g : Same Q C D) : Same Q (A.join C) (B.join D) :=
  ⟨f.forth.join g.forth,f.back.join g.back⟩

theorem Move.valid (h : Move Q A B) (ha : A.Valid) : B.Valid := by
  obtain ⟨m,hm,he⟩ := h
  unfold Valid
  rw [← he]
  exact arrows.comp (𝓚.arr hm.maps) ha

theorem perm_mul {X Y Z : Type} [Fintype X] [DecidableEq Y]
    (e : X ≃ Y) (M : Matrix X Z (Local p)) (x : X) (z : Z) :
    (perm (Local p) e * M) (e x) z = M x z := by
  classical
  simp [perm,Matrix.mul_apply,e.injective.eq_iff]

theorem same_perm (A B : Wave b hb Λ) (e : A.obj.V ≃ B.obj.V)
    (s : Q.Support A.label B.label (perm (Local p) e) ∧
      Q.Support B.label A.label (perm (Local p) e.symm))
    (h : ∀ x, A.vec x () = B.vec (e x) ()) : Same Q A B := by
  refine ⟨⟨_,s.1,?_⟩,⟨_,s.2,?_⟩⟩
  · ext i j
    obtain ⟨x,rfl⟩ := e.surjective i
    rw [perm_mul]
    exact h x
  · ext i j
    have hi := perm_mul e.symm B.vec (e i) j
    rw [Equiv.symm_apply_apply] at hi
    exact hi.trans (h i).symm

theorem assoc (hQ : Q.Ribbon hs) (A B C : Wave b hb Λ) :
    Same Q ((A.join B).join C) (A.join (B.join C)) :=
  same_perm _ _ (Equiv.prodAssoc A.obj.V B.obj.V C.obj.V)
    (hQ.assoc A.label B.label C.label) (fun _ => mul_assoc _ _ _)

theorem left (hQ : Q.Ribbon hs) (A : Wave b hb Λ) :
    Same Q ((unit b hb Λ).join A) A :=
  same_perm _ _ (Equiv.punitProd A.obj.V) (hQ.lunit A.label) (fun x => by
    change (1 : Matrix Unit Unit (Local p)) () () * A.vec x.2 () = A.vec x.2 ()
    simp)

theorem right (hQ : Q.Ribbon hs) (A : Wave b hb Λ) :
    Same Q (A.join (unit b hb Λ)) A :=
  same_perm _ _ (Equiv.prodPUnit A.obj.V) (hQ.runit A.label) (fun x => by
    change A.vec x.1 () * (1 : Matrix Unit Unit (Local p)) () () = A.vec x.1 ()
    simp)

end Wave
end Central
end LeanK6.Power.Half.Double.Fus
