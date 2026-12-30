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
public import LeanK6.InvariantTensors.Contractions.Bend
public import LeanK6.InvariantTensors.TensorLattice.Words.Conclusion
public import LeanK6.TensorNorms.WordNorms.Wave
public import LeanK6.TensorNorms.SimpleObjects.Dual

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.SimpleWords.Simultaneous
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ} {r : NormFamily b hb} (h : Simultaneous hs N r)
    {X Y U V W : Letter.{0} t (read b)}
local notation "K" => Local p

theorem free {u : Form b hb U} {v : Form b hb V} {g : Matrix V.V U.V K}
    (c : Ribbon.Free hs u v g) : h.central.Support u v g := by
  cases c with
  | ident u => exact h.ident u
  | inc u i => exact h.ribbon.inc u i
  | proj u i => exact h.ribbon.proj u i
  | assoc u v w => exact (h.assoc u v w).1
  | assocInv u v w => exact (h.assoc u v w).2
  | lunit u => exact (h.lunit _).1
  | lunitInv u => exact (h.lunit _).2
  | runit u => exact (h.runit _).1
  | runitInv u => exact (h.runit _).2
  | dunit => exact h.dunit.1
  | dunitInv => exact h.dunit.2
  | reverse u v => exact (h.reverse u v).1
  | reverseInv u v => exact (h.reverse u v).2
  | pivot u => exact (h.pivot _).1
  | pivotInv u => exact (h.pivot _).2
  | braid u v => exact h.braid u v
  | unbraid u v => exact h.unbraid u v
  | cup u => exact h.cup u
  | cupLeft u => exact h.cupLeft u
  | capLeft u => exact h.capLeft u
  | cap u => exact h.cap u

theorem plain {u : Form b hb U} {v : Form b hb V} {g : Matrix V.V U.V K}
    (q : TensorContractions.Plain hs u v g) : h.central.Support u v g := by
  induction q with
  | constant q => exact h.free q
  | comp _ _ hg hf => exact hg.comp hf
  | tensor _ _ hf hg => exact hf.tensor hg

include h
theorem unary {x : Form b hb X} {y : Form b hb Y} {u : Form b hb U} {v : Form b hb V}
    {F : Matrix Y.V X.V K → Matrix V.V U.V K} (q : TensorContractions.Unary hs x y u v F) (f : Maps X Y) :
    r x y f ≤ r u v (q.linear f) := by
  induction q with
  | input => exact le_rfl
  | @post U V W u v w F g q p ih =>
    exact ih.trans ((le_add_of_nonneg_left ((h.plain p).val p.maps)).trans
      (h.comp u v w ⟨_,p.maps⟩ (q.linear f)))
  | @pre U V W u v w F g q p ih =>
    exact ih.trans ((le_add_of_nonneg_right ((h.plain p).val p.maps)).trans
      (h.comp w u v (q.linear f) ⟨_,p.maps⟩))
  | @tensorLeft U V W Z u v w z F g q p ih =>
    exact ih.trans ((le_add_of_nonneg_left ((h.plain p).val p.maps)).trans
      (h.tensor w z u v ⟨_,p.maps⟩ (q.linear f)))
  | @tensorRight U V W Z u v w z F g q p ih =>
    exact ih.trans ((le_add_of_nonneg_right ((h.plain p).val p.maps)).trans
      (h.tensor u v w z (q.linear f) ⟨_,p.maps⟩))

variable (u : Form b hb U) (v : Form b hb V) (w : Form b hb W)

theorem left_isometry (f : Maps W (Simple.tensor b hb U V)) :
    r ((u.dual hs).tensor w) v ((TensorContractions.bend_left hs u v w).linear f) =
      r w (u.tensor v) f := by
  refine le_antisymm ?_ (h.unary (TensorContractions.bend_left hs u v w) f)
  have z := h.unary (TensorContractions.unbend_left hs u v w) ((TensorContractions.bend_left hs u v w).linear f)
  rw [TensorContractions.unbend_left_linear,TensorContractions.bend_left_linear,LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at z
  exact z

theorem right_isometry (f : Maps W (Simple.tensor b hb V U)) :
    r (w.tensor (u.dual hs)) v ((TensorContractions.bend_right hs u v w).linear f) =
      r w (v.tensor u) f := by
  refine le_antisymm ?_ (h.unary (TensorContractions.bend_right hs u v w) f)
  let e := TensorContractions.rightAdjunction hs u v w
  have z : r (w.tensor (u.dual hs)) v (e f) ≤ r w (v.tensor u) (e.symm (e f)) :=
    h.unary (TensorContractions.unbend_right hs u v w) (e f)
  rw [LinearEquiv.symm_apply_apply] at z
  exact z

theorem unbend_isometry (f : Maps (Simple.tensor b hb W (Simple.dual b hb hs U)) V) :
    r w (v.tensor u) ((TensorContractions.unbend_right hs u v w).linear f) =
      r (w.tensor (u.dual hs)) v f := by
  let e := TensorContractions.rightAdjunction hs u v w
  have z : r (w.tensor (u.dual hs)) v (e (e.symm f)) = r w (v.tensor u) (e.symm f) :=
    h.right_isometry u v w _
  rw [LinearEquiv.apply_symm_apply] at z
  exact z.symm

theorem preserve {x : Form b hb X} {y : Form b hb Y} {u : Form b hb U} {v : Form b hb V}
    {F : Matrix Y.V X.V K → Matrix V.V U.V K} {G : Matrix V.V U.V K → Matrix Y.V X.V K}
    (a : TensorContractions.Unary hs x y u v F) (c : TensorContractions.Unary hs u v x y G)
    (inv : ∀ f, G (F f) = f) (f : Maps X Y) :
    r u v (a.linear f) = r x y f := by
  have id : c.linear (a.linear f) = f := Subtype.ext (inv f.val)
  refine le_antisymm ?_ (h.unary a f)
  exact (h.unary c (a.linear f)).trans_eq (congrArg (r x y) id)

theorem transpose_isometry (f : Maps U V) :
    r (v.dual hs) (u.dual hs) ⟨f.valᵀ,Simple.transpose_maps b hb hs f.property⟩ =
      r u v f := by
  let A : TensorContractions.Unary hs u v u (v.tensor .unit)
      (fun f => perm K (Equiv.prodPUnit V.V).symm * f) :=
    TensorContractions.Unary.input.post (.constant (.runitInv v))
  let a := A.linear f
  have ha : r u (v.tensor .unit) a = r u v f :=
    h.preserve A (TensorContractions.Unary.input.post (.constant (.runit v))) (by
      intro g
      erw [id_eq,← Matrix.mul_assoc,Simple.perm_symm K (Equiv.prodPUnit V.V).symm,Matrix.one_mul]) f
  let d := (TensorContractions.bend_left hs v .unit u).linear a
  have hd : r ((v.dual hs).tensor u) .unit d = r u v f :=
    (h.left_isometry v .unit u a).trans ha
  let I := (1 : Matrix V.V V.V K) ⊗ₖ (1 : Matrix U.V U.V K)
  have hI : I = 1 := Matrix.one_kronecker_one
  let B := (TensorContractions.Unary.input (s := hs) (x := (v.dual hs).tensor u) (y := .unit)).pre
    (.tensor (.constant (.ident (v.dual hs))) (.constant (.pivotInv u)))
  let e := B.linear d
  have he : r ((v.dual hs).tensor ((u.dual hs).dual hs)) .unit e = r u v f := by
    refine Eq.trans (h.preserve B (TensorContractions.Unary.input.pre
      (.tensor (.constant (.ident (v.dual hs))) (.constant (.pivot u)))) ?_ d) hd
    intro g
    change (show Matrix Unit (V.V × U.V) K from g) * I * I = _
    rw [hI,Matrix.mul_one,Matrix.mul_one]
  let m := (TensorContractions.unbend_right hs (u.dual hs) .unit (v.dual hs)).linear e
  have hm : r (v.dual hs) (.tensor .unit (u.dual hs)) m = r u v f :=
    (h.unbend_isometry (u.dual hs) .unit (v.dual hs) e).trans he
  let C := (TensorContractions.Unary.input (s := hs) (x := v.dual hs)
    (y := Form.tensor .unit (u.dual hs))).post (.constant (.lunit (u.dual hs)))
  have hc : r (v.dual hs) (u.dual hs) (C.linear m) = r u v f := by
    refine Eq.trans (h.preserve C (TensorContractions.Unary.input.post (.constant (.lunitInv (u.dual hs))))
      ?_ m) hm
    intro g
    erw [id_eq,← Matrix.mul_assoc,Simple.perm_symm,Matrix.one_mul]
    rfl
  refine Eq.trans (congrArg (r _ _) ?_) hc
  apply Subtype.ext
  ext i j
  change f.val j i = (perm K (Equiv.punitProd U.V) * (show Matrix (Unit × U.V) V.V K from m.val)) i j
  rw [Simple.perm_mul]
  refine Eq.trans ?_ (TensorContractions.unbend_right_entry hs (u.dual hs) .unit (v.dual hs)
    e i () j).symm
  change f.val j i = ((show Matrix Unit (V.V × U.V) K from d.val) * I) () (j,i)
  rw [hI,Matrix.mul_one]
  refine Eq.trans ?_ (Simple.bend_entry (A := V.V) (B := Unit) (C := U.V) a.val j () i).symm
  change f.val j i = (perm K (Equiv.prodPUnit V.V).symm * f.val) (j,()) i
  rw [Simple.perm_mul]
  rfl

end LeanK6.Divisibility.SimpleWords.Simultaneous
end
