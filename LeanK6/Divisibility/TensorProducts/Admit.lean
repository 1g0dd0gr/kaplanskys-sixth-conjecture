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

public import LeanK6.Divisibility.TensorProducts.Fee
public import LeanK6.Divisibility.TensorProducts.Turn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A pure-sum calculus for central maps of exterior tensor words. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5300

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {y : Slot (ι × ι) → Local p} {he : y = grid (read b) (cop (read b))}
  {N : ℕ} (Q : Central b hb N)
  {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → Local p}
  {G : Generators t (read b) (matrixTable d)}
  (γ : Block.Realizes.{0} G z)

def Tile.join (X Y : Tile b hb) : Tile b hb :=
  ⟨Letter.tensor b hb (read_valid b hb) X.L Y.L,Letter.tensor b hb (read_valid b hb) Y.R X.R,
   X.l.tensor Y.l,Y.r.tensor X.r⟩

def Tile.arrange (X Y : Tile b hb) : (X.V × Y.V) ≃ (X.join Y).V :=
  turn X.L.V X.R.V Y.L.V Y.R.V

def Tile.TensorOn {t : Table ι} {x : Slot ι → Local p}
    (A B C D A' B' C' D' : Letter.{0} t x) : Prop :=
  ∀ (a : Maps A A') (c : Maps B B') (u : Maps C C') (v : Maps D D'),
    perm (Local p) (turn A'.V B'.V C'.V D'.V) *
      ((a.val ⊗ₖ c.val) ⊗ₖ (u.val ⊗ₖ v.val)) * perm (Local p) (turn A.V B.V C.V D.V).symm =
      (a.val ⊗ₖ u.val) ⊗ₖ (v.val ⊗ₖ c.val)

def Tile.TensorRule (t : Table ι) (x : Slot ι → Local p) : Prop :=
  ∀ A B C D A' B' C' D' : Letter.{0} t x, Tile.TensorOn A B C D A' B' C' D'

omit [DecidableEq ι] in
theorem Tile.tensor_of_turn (t : Table ι) (x : Slot ι → Local p) : Tile.TensorRule t x :=
  fun _ _ _ _ _ _ _ _ a c u v => turnMul (Local p) a.val c.val u.val v.val

inductive Admits (X Y : Tile b hb) (r : WithTop ℝ) : Matrix Y.V X.V (Local p) → Prop
| zero : Admits X Y r 0
| plus {F G} (hF : Admits X Y r F) (hG : Admits X Y r G) : Admits X Y r (F + G)
| basis (f : Maps X.L Y.L) (g : Maps X.R Y.R)
    (h : r ≤ Q.r X.l Y.l f + Q.r X.r Y.r g) : Admits X Y r (f.val ⊗ₖ g.val)

namespace Admits
variable {Q : Central b hb N} {X Y Z W : Tile b hb} {r s : WithTop ℝ}

theorem lower {F : Matrix Y.V X.V (Local p)} (h : Admits Q X Y r F) (e : s ≤ r) :
    Admits Q X Y s F := by
  induction h with
  | zero => exact zero
  | plus _ _ h k => exact plus h k
  | basis f g h => exact basis f g (e.trans h)

theorem sum {I : Type} [Fintype I] (A : I → Matrix Y.V X.V (Local p))
    (h : ∀ i, Admits Q X Y r (A i)) : Admits Q X Y r (∑ i, A i) :=
  Finset.sum_induction A _ (fun _ _ => plus) zero (fun i _ => h i)

theorem of_fee (F : Maps (X.out hs he) (Y.out hs he)) (h : r ≤ Tile.fee Q X Y F) :
    Admits Q X Y r F.val := by
  let e := separate b hb hs he X.L X.R Y.L Y.R
  have hd : ProjectiveBound (Q.r X.l Y.l) (Q.r X.r Y.r) (e.symm F) r :=
    ((Q.norm X.l Y.l).projective_iff (Q.norm X.r Y.r)
      (fun x r h => local_spherical p x r h) (ν_surjective p) _ r).mp h
  obtain ⟨n,f,g,hfg,k⟩ := hd
  have eq : F.val = ∑ i, (f i).val ⊗ₖ (g i).val := by
    have eq := congrArg e hfg
    rw [e.apply_symm_apply,map_sum] at eq
    rw [← eq,Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ =>
      separate_tmul b hb hs he X.L X.R Y.L Y.R (f i) (g i)
  rw [eq]
  exact sum _ fun i => basis (f i) (g i) (k i)

theorem gives_fee {F : Matrix Y.V X.V (Local p)} (h : Admits Q X Y r F) :
    ∃ f : Maps (X.out hs he) (Y.out hs he), f.val = F ∧ r ≤ Tile.fee Q X Y f := by
  have k := Tile.fee_norm (hs:=hs) (he:=he) Q X Y
  induction h with
  | zero => exact ⟨0,rfl,by rw [k.zero]; exact le_top⟩
  | plus _ _ h₁ h₂ =>
    obtain ⟨f,hf,a⟩ := h₁
    obtain ⟨g,hg,c⟩ := h₂
    exact ⟨f+g,by rw [← hf,← hg]; rfl,(le_min a c).trans (k.add f g)⟩
  | basis f g e =>
    exact ⟨separate b hb hs he X.L X.R Y.L Y.R (f ⊗ₜ[Local p] g),
      separate_tmul b hb hs he X.L X.R Y.L Y.R f g,
      e.trans_eq (Tile.fee_on_pure (hs:=hs) (he:=he) Q X Y f g).symm⟩

theorem comp {F : Matrix Y.V X.V (Local p)} {G : Matrix Z.V Y.V (Local p)}
    (g : Admits Q Y Z s G) (f : Admits Q X Y r F) : Admits Q X Z (s+r) (G * F) := by
  induction g with
  | zero => rw [Matrix.zero_mul]; exact zero
  | plus _ _ h k => rw [Matrix.add_mul]; exact plus h k
  | basis a c hc =>
    induction f with
    | zero => rw [Matrix.mul_zero]; exact zero
    | plus _ _ h k => rw [Matrix.mul_add]; exact plus h k
    | basis u v h =>
      rw [← Matrix.mul_kronecker_mul]
      refine basis ⟨a.val*u.val,Maps.comp a.property u.property⟩
        ⟨c.val*v.val,Maps.comp c.property v.property⟩ ?_
      apply (add_le_add hc h).trans
      rw [add_add_add_comm]
      exact add_le_add (Q.comp _ _ _ a u) (Q.comp _ _ _ c v)

theorem product {F : Matrix Y.V X.V (Local p)} {G : Matrix W.V Z.V (Local p)}
    (f : Admits Q X Y r F) (g : Admits Q Z W s G)
    (tw : Tile.TensorRule t (read b) := Tile.tensor_of_turn t (read b)) :
    Admits Q (X.join Z) (Y.join W) (r+s)
      (perm (Local p) (Y.arrange W) * (F ⊗ₖ G) * perm (Local p) (X.arrange Z).symm) := by
  induction f with
  | zero => rw [Matrix.zero_kronecker,Matrix.mul_zero,Matrix.zero_mul]; exact zero
  | plus _ _ h k => rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]; exact plus h k
  | basis a c hc =>
    induction g with
    | zero => rw [Matrix.kronecker_zero,Matrix.mul_zero,Matrix.zero_mul]; exact zero
    | plus _ _ h k => rw [Matrix.kronecker_add,Matrix.mul_add,Matrix.add_mul]; exact plus h k
    | basis u v h =>
      have k : Admits Q (X.join Z) (Y.join W) (r+s)
          ((a.val ⊗ₖ u.val) ⊗ₖ (v.val ⊗ₖ c.val)) := by
        refine basis (Q:=Q) (X:=X.join Z) (Y:=Y.join W) (r:=r+s)
          ⟨a.val ⊗ₖ u.val, Maps.tensor b hb a.property u.property⟩
          ⟨v.val ⊗ₖ c.val, Maps.tensor b hb v.property c.property⟩ ?_
        apply (add_le_add hc h).trans
        rw [add_add_add_comm,add_comm (Q.r X.r Y.r c)]
        exact add_le_add (Q.tensor X.l Y.l Z.l W.l a u) (Q.tensor Z.r W.r X.r Y.r v c)
      exact (tw X.L X.R Z.L Z.R Y.L Y.R W.L W.R a c u v).symm ▸ k

theorem id (A : Q.Ribbon hs) (X : Tile b hb) : Admits Q X X 0 1 := by
  obtain ⟨hi,h⟩ := A.ident X.l
  obtain ⟨hj,k⟩ := A.ident X.r
  have a := basis (Q:=Q) (X:=X) (Y:=X) ⟨1,hi⟩ ⟨1,hj⟩ (add_nonneg h k)
  change Admits Q X X 0 ((1 : Matrix X.L.V X.L.V (Local p)) ⊗ₖ (1 : Matrix X.R.V X.R.V (Local p))) at a
  rw [Matrix.one_kronecker_one] at a
  exact a

theorem good {f : Matrix Y.L.V X.L.V (Local p)} {g : Matrix Y.R.V X.R.V (Local p)}
    (hf : Q.Support X.l Y.l f) (hg : Q.Support X.r Y.r g) :
    Admits Q X Y 0 (f ⊗ₖ g) :=
  basis ⟨f,hf.choose⟩ ⟨g,hg.choose⟩ (add_nonneg hf.choose_spec hg.choose_spec)

end Admits
end LeanK6.TraceBounds.External
