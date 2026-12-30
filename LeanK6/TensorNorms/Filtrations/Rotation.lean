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

public import LeanK6.TensorNorms.Filtrations.Branches

@[expose] public section

/-! # Changing tensor charts without moving the bar -/
noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module LeanK6.PartialTrace
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)} {E F : Type}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {P B : Type} [Fintype P] [Fintype B] [DecidableEq B]
    {X : Type*} {G : Aux K X P} {q : Matrix B P K} {n m : ℕ} {c ratio : ℝ}

structure Same (T S : Packet w) where
  iso : T.V ≃ₗ[K] S.V
  a : S.act ∘ iso = T.act
  r : S.ref ∘ iso = T.ref

namespace Same
variable {S T : Packet w}

theorem cut (d : Same T S) : ∃ Z : Packet w, Z.rank = 0 ∧ Nonempty (Packet.Cut S T Z) := by
  let M := (⊥ : Submodule K S.V)
  let Z : Packet w := ⟨M,S.act ∘ M.subtype,S.ref ∘ M.subtype,
    S.law.restrict M,S.base.restrict M⟩
  have h {s : S.V → WithTop ℝ} (h : IsNorm w s) :
      IsQuotient (0 : S.V →ₗ[K] M) s (s ∘ M.subtype) := by
    intro y
    have hy : y.val = 0 := y.property
    change (∀ x, (0 : S.V →ₗ[K] M) x = y → s x ≤ s y.val) ∧
      ∃ x, (0 : S.V →ₗ[K] M) x = y ∧ s x = s y.val
    rw [hy,h.zero]
    exact ⟨fun _ _ => le_top,0,Subtype.ext hy.symm,h.zero⟩
  refine ⟨Z,?_,⟨⟨d.iso.toLinearMap,0,d.iso.injective,?_,d.a,d.r,h S.law,h S.base⟩⟩⟩
  · change (finrank K ↥(⊥ : Submodule K S.V) : ℝ) = 0
    simp
  · rw [LinearMap.ker_zero]
    exact LinearMap.range_eq_top.mpr d.iso.surjective

omit [Fintype B] [DecidableEq B] in
theorem walk (d : Same T S) (h : Walk G q w n c ratio m T) :
    Walk G q w n c ratio m S := by
  cases h with
  | endPath => exact .endPath _
  | next M recover =>
    obtain ⟨Z,hZ,⟨cut⟩⟩ := d.cut
    have rank : S.rank = T.rank := congrArg Nat.cast d.iso.symm.finrank_eq
    let N : Layer G q n c ratio S _ := {
      size := rank.le.trans M.size
      whole := M.whole
      other := M.other
      cut := M.cut
      residual := M.residual
      main := M.main
      rest := M.rest + {Z}
      xi := by rw [← add_assoc]; exact .split cut M.xi (.leaf _)
      down := M.down
      up := M.up
      norm := M.norm
      actual := M.actual
      change := M.change
      projection := M.projection
      finish := M.finish
      port := M.port
    }
    apply Walk.next N
    intro U hU pos
    rcases hU with l|r
    · rcases Multiset.mem_add.mp l with u|z
      · exact recover U (.inl u) pos
      · rw [Multiset.mem_singleton.mp z,hZ] at pos
        exact (lt_irrefl _ pos).elim
    · exact recover U (.inr r) pos
end Same

namespace Stage
variable (S : Stage w E F) (A : Slot K E V) (B : Slot K F W)
    (l : V ≃ₗ[K] S.V) (r : W ≃ₗ[K] S.W)
def reframe : Stage w E F :=
  sides (S.hs.pullback l.toLinearMap l.injective) (S.hr.pullback r.toLinearMap r.injective)
    (S.ha.pullback (TensorProduct.congr l r).toLinearMap (TensorProduct.congr l r).injective) A B

def reframe_same (balls : ScalarBalls w) (full : Function.Surjective w) :
    Same ((S.reframe A B l r).packet balls full) (S.packet balls full) where
  iso := TensorProduct.congr l r
  a := rfl
  r := by
    apply funext
    intro z
    exact projective_embedding (s := S.s ∘ l.toLinearMap) (r := S.r ∘ r.toLinearMap)
      (s' := S.s) (r' := S.r) l.toLinearMap r.toLinearMap l.symm.toLinearMap r.symm.toLinearMap
      l.symm_apply_apply r.symm_apply_apply (fun _ => le_rfl) (fun _ => le_rfl)
      (fun x => by simp) (fun x => by simp) z

theorem reframe_path
    (left : ∀ f x, S.A.op f (l x) = l (A.op f x))
    (right : ∀ f x, S.B.op f (r x) = r (B.op f x)) :
    Path S (S.reframe A B l r) := by
  let j : Arrow (S.reframe A B l r) S :=
    ⟨l.toLinearMap,r.toLinearMap,left,right⟩
  exact .pull (.here _) j (TensorProduct.congr l r).injective rfl rfl rfl
end Stage
end LeanK6.Flag.TensorSlots

end

/-!
# Conjugation of the action on a displaced tail

After an untouched word is moved to one side, its full endomorphism
action is conjugated. The two squares for q and its dual are preserved
under changes of multiplicity space without bounds on the individual
matrix units.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots.Slot
open Module
open scoped TensorProduct
variable {K E V W L U N H P B : Type} [Field K]
    [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup L] [Module K L]
    [AddCommGroup U] [Module K U] [AddCommGroup N] [Module K N]
    [AddCommGroup H] [Module K H]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]

def rotate (A : Slot K E V) (t : W ≃ₗ[K] V) : Slot K E W where
  op := {
    toFun m := t.symm.toLinearMap.comp ((A.op m).comp t.toLinearMap)
    map_add' f g := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
    map_smul' a f := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }
  one := by
    apply LinearMap.ext
    intro x
    change t.symm (A.op LinearMap.id (t x)) = x
    rw [A.one,LinearMap.id_apply,t.symm_apply_apply]
  mul f g x := by
    change t.symm (A.op f (t (t.symm (A.op g (t x))))) = t.symm (A.op (f.comp g) (t x))
    rw [t.apply_symm_apply,A.mul]

theorem rotate_apply (A : Slot K E V) (t : W ≃ₗ[K] V) (m : End K E) (x : W) :
    t ((A.rotate t).op m x) = A.op m (t x) := t.apply_symm_apply _

def moveLeft (A : Slot K E (L ⊗[K] V)) (N : Type) [AddCommGroup N] [Module K N] :
    Slot K E ((L ⊗[K] N) ⊗[K] V) :=
  (A.addRight N).rotate (TensorProduct.rightComm K _ _ _)

def moveRight (A : Slot K E (V ⊗[K] U)) (N : Type) [AddCommGroup N] [Module K N] :
    Slot K E (V ⊗[K] (U ⊗[K] N)) :=
  (A.addRight N).rotate (TensorProduct.assoc K _ _ _).symm

theorem commute_left (q : V →ₗ[K] W) (x : (L ⊗[K] N) ⊗[K] V) :
    TensorProduct.rightComm K L N W (Coev.left q (L ⊗[K] N) x) =
      (Coev.left q L).rTensor N (TensorProduct.rightComm K L N V x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul l v =>
    induction l using TensorProduct.inductionOn with
    | add _ _ h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | tmul l n =>
      simp only [Coev.left,TensorProduct.map_tmul,LinearMap.id_apply,
        TensorProduct.rightComm_tmul,LinearMap.rTensor_tmul]

theorem commute_right (j : V →ₗ[K] W) (x : V ⊗[K] (U ⊗[K] N)) :
    (TensorProduct.assoc K W U N).symm (TensorProduct.map j LinearMap.id x) =
      (j.rTensor U).rTensor N ((TensorProduct.assoc K V U N).symm x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul l v =>
    induction v using TensorProduct.inductionOn with
    | add _ _ h k => simp only [TensorProduct.tmul_add,map_add,h,k]
    | tmul u n =>
      simp only [TensorProduct.map_tmul,LinearMap.id_apply,
        TensorProduct.assoc_symm_tmul,LinearMap.rTensor_tmul]

def Descends (A : Slot K E V) (p : V →ₗ[K] W) : Prop :=
  ∀ f, ∃ g : End K W, p.comp (A.op f) = g.comp p
def Preserves (A : Slot K E V) (i : W →ₗ[K] V) : Prop :=
  ∀ f, ∃ g : End K W, (A.op f).comp i = i.comp g

theorem leftStable {A : Slot K E (L ⊗[K] V)} {p : V →ₗ[K] W}
    (h : A.Descends (Coev.left p L)) (N : Type) [AddCommGroup N] [Module K N] :
    (A.moveLeft N).Stable (Coev.k p (L ⊗[K] N)) := by
  intro m x hx
  obtain ⟨g,hg⟩ := h m
  rw [Coev.k,LinearMap.mem_ker] at hx ⊢
  apply (TensorProduct.rightComm K L N W).injective
  rw [map_zero,commute_left,moveLeft,rotate_apply]
  change (Coev.left p L).rTensor N ((A.op m).rTensor N (TensorProduct.rightComm K L N V x)) = 0
  rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,hg,LinearMap.rTensor_comp,
    LinearMap.comp_apply,← commute_left,hx,map_zero,map_zero]

theorem rightStable {A : Slot K E (V ⊗[K] U)} {i : W →ₗ[K] V}
    (h : A.Preserves (i.rTensor U)) (N : Type) [AddCommGroup N] [Module K N] :
    (A.moveRight N).Stable (LinearMap.range (i.rTensor (U ⊗[K] N))) := by
  rintro m _ ⟨x,rfl⟩
  obtain ⟨g,hg⟩ := h m
  let t := TensorProduct.assoc K W U N
  refine ⟨t (g.rTensor N (t.symm x)),?_⟩
  apply (TensorProduct.assoc K V U N).symm.injective
  rw [moveRight,rotate_apply]
  change (TensorProduct.assoc K V U N).symm (TensorProduct.map i LinearMap.id
    (t (g.rTensor N (t.symm x)))) = (A.op m).rTensor N ((TensorProduct.assoc K V U N).symm
    (TensorProduct.map i LinearMap.id x))
  rw [commute_right,commute_right]
  change (i.rTensor U).rTensor N (t.symm (t _)) = (A.op m).rTensor N ((i.rTensor U).rTensor N _)
  rw [t.symm_apply_apply,← LinearMap.comp_apply,← LinearMap.rTensor_comp,
    ← hg,LinearMap.rTensor_comp,LinearMap.comp_apply]
end LeanK6.Flag.TensorSlots.Slot

end
