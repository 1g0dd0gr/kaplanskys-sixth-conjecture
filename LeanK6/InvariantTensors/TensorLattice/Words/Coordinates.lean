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

public import LeanK6.InvariantTensors.TensorLattice.Words.Blocks

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


def colors (i : Plain S × Plain S) : Color b hb := T.colors (i.1.val,i.2.val)
abbrev Stage := Env (colors T)
abbrev tasks (N : ℕ) := tests hs N (colors T)

def basis (g : Stage T) (u v : Plain S) : Basis (T.Idx u.val v.val) k (T.hom u.val v.val) :=
  changed (T.standard u.val v.val) (g (u,v))

namespace Blocks
variable {T} {u v w z : W S} (D : Blocks T u) (E : Blocks T v)

abbrev word (i : D.I) := (D.part i).val

abbrev piece (i : D.I) (j : E.I) := T.hom (D.word i) (E.word j)

def block (i : D.I) (j : E.I) : T.hom u v →ₗ[k] D.piece E i j where
  toFun f := ⟨E.proj j * f.val * D.inc i,Maps.comp (Maps.comp (E.hp j) f.property) (D.hi i)⟩
  map_add' f g := by
    apply Subtype.ext
    exact (show E.proj j * (f.val + g.val) * D.inc i = _ by rw [Matrix.mul_add,Matrix.add_mul]; rfl)
  map_smul' a f := by
    apply Subtype.ext
    exact (show E.proj j * (a • f.val) * D.inc i = _ by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl)

def insert (i : D.I) (j : E.I) (a : D.piece E i j) : T.hom u v :=
  ⟨E.inc j * a.val * D.proj i,Maps.comp (Maps.comp (E.hi j) a.property) (D.hp i)⟩

theorem block_insert (i : D.I) (j : E.I) (a : D.piece E i j) :
    D.block E i j (D.insert E i j a) = a := by
  apply Subtype.ext
  change E.proj j * (E.inc j * a.val * D.proj i) * D.inc i = a.val
  rw [Matrix.mul_assoc (E.proj _),Matrix.mul_assoc (E.inc _ * _),D.same,Matrix.mul_one,
    ← Matrix.mul_assoc,E.same,Matrix.one_mul]

theorem block_insert_off (i i' : D.I) (j j' : E.I) (a : D.piece E i' j')
    (h : i ≠ i' ∨ j ≠ j') : D.block E i j (D.insert E i' j' a) = 0 := by
  apply Subtype.ext
  change E.proj j * (E.inc j' * a.val * D.proj i') * D.inc i = 0
  rcases h with h|h
  · rw [Matrix.mul_assoc (E.proj _),Matrix.mul_assoc (E.inc _ * _),D.off i' i h.symm,
      Matrix.mul_zero,Matrix.mul_zero]
  · rw [← Matrix.mul_assoc (E.proj _),← Matrix.mul_assoc (E.proj _),E.off _ _ h,
      Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]

theorem block_sum (f : ∀ i j, D.piece E i j) (i : D.I) (j : E.I) :
    D.block E i j (∑ a, ∑ c, D.insert E a c (f a c)) = f i j := by
  simp only [map_sum]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j,block_insert]
    exact fun c h => D.block_insert_off E _ _ _ _ _ (.inr h.symm)
  · exact fun a h => Finset.sum_eq_zero fun _ _ => D.block_insert_off E _ _ _ _ _ (.inl h.symm)

theorem assemble (f : T.hom u v) :
    (∑ i, ∑ j, D.insert E i j (D.block E i j f)) = f := by
  apply Subtype.ext
  simp only [Submodule.coe_sum]
  change ∑ i, ∑ j, E.inc j * (E.proj j * f.val * D.inc i) * D.proj i = f.val
  calc
    _ = (∑ j, E.inc j * E.proj j) * f.val * (∑ i, D.inc i * D.proj i) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = f.val := by rw [D.total,E.total,Matrix.one_mul,Matrix.mul_one]

abbrev Indices := Σ i : D.I, Σ j : E.I, T.Idx (D.word i) (E.word j)

def coordinates (g : Stage T) : T.hom u v →ₗ[k] D.Indices E → k :=
  LinearMap.pi fun s => ((basis T g (D.part s.1) (E.part s.2.1)).coord s.2.2).comp
    (D.block E s.1 s.2.1)

theorem bijective (g : Stage T) : Function.Bijective (D.coordinates E g) := by
  constructor
  · intro f f' e
    have h (i : D.I) (j : E.I) : D.block E i j f = D.block E i j f' := by
      apply (basis T g (D.part i) (E.part j)).equivFun.injective
      exact funext fun l => congrFun e ⟨i,j,l⟩
    refine (D.assemble E f).symm.trans ?_
    simp only [h]
    exact D.assemble E f'
  intro a
  let f (i : D.I) (j : E.I) := (basis T g (D.part i) (E.part j)).equivFun.symm fun l => a ⟨i,j,l⟩
  refine ⟨∑ i, ∑ j, D.insert E i j (f i j),?_⟩
  funext ⟨i,j,l⟩
  change (basis T g (D.part i) (E.part j)).equivFun
    (D.block E i j (∑ a, ∑ c, D.insert E a c (f a c))) l = _
  rw [block_sum]
  exact congrFun ((basis T g (D.part i) (E.part j)).equivFun.apply_symm_apply _) l

def assembled (g : Stage T) : Basis (D.Indices E) k (T.hom u v) :=
  Basis.ofEquivFun (LinearEquiv.ofBijective _ (D.bijective E g))

def number (g : Stage T) : D.Indices E ≃ T.Idx u v :=
  Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (D.assembled E g)).symm

def reindexed (g : Stage T) : Basis (T.Idx u v) k (T.hom u v) :=
  (D.assembled E g).reindex (D.number E g)

theorem repr_reindexed (g : Stage T) (f : T.hom u v) (i : D.I) (j : E.I)
    (l : T.Idx (D.word i) (E.word j)) :
    (D.reindexed E g).repr f (D.number E g ⟨i,j,l⟩) =
      (basis T g (D.part i) (E.part j)).repr (D.block E i j f) l := by
  rw [reindexed,Basis.repr_reindex_apply,Equiv.symm_apply_apply,assembled,
    Basis.ofEquivFun_repr_apply]
  rfl

end Blocks

section Changes
variable {m : ℕ} {K X : Type} [Field K] [AddCommGroup X] [Module K X]

def changeOf (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) : Change m K where
  mat c := LinearMap.toMatrix' (if c then e.toLinearMap else e.symm.toLinearMap)
  inv c := by
    cases c <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      ← LinearMap.toMatrix'_comp,LinearEquiv.comp_symm,
      LinearEquiv.symm_comp,LinearMap.toMatrix'_id]

theorem repr_changeOf (A B : Basis (Fin m) K X) (x : X) (i : Fin m) :
    (changed A (changeOf (A.equivFun.symm.trans B.equivFun))).repr x i = B.repr x i := by
  rw [changed,Basis.ofEquivFun_repr_apply,LinearEquiv.trans_apply]
  change (LinearMap.toMatrix' (A.equivFun.symm.trans B.equivFun).toLinearMap *ᵥ A.equivFun x) i = _
  rw [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,Basis.equivFun_apply]

end Changes

def expand (g : Stage T) : T.Stage :=
  fun x => changeOf ((T.standard x.1 x.2).equivFun.symm.trans
    (((blocks T x.1).reindexed (blocks T x.2) g).equivFun))

theorem repr_expand (g : Stage T) (u v : W S) (f : T.hom u v)
    (i : (blocks T u).I) (j : (blocks T v).I)
    (l : T.Idx ((blocks T u).word i) ((blocks T v).word j)) :
    (T.basis (expand T g) u v).repr f ((blocks T u).number (blocks T v) g ⟨i,j,l⟩) =
      (basis T g ((blocks T u).part i) ((blocks T v).part j)).repr
        ((blocks T u).block (blocks T v) i j f) l :=
  (repr_changeOf _ ((blocks T u).reindexed (blocks T v) g) _ _).trans
    ((blocks T u).repr_reindexed (blocks T v) g f i j l)

end LeanK6.Divisibility.SimpleWords
