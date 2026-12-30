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

public import LeanK6.TensorNorms.Filtrations.Presentation
public import LeanK6.TensorNorms.Filtrations.Cells

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix LeanK6.GroundField LeanK6.Power.Half
variable {K P B J Y : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {s : ι → ι → K} (A : Coaction x J) (hs : ReverseLaw t x s)
    (U : Action t K P) (R : Action t K Y) (hx : Valid t x)
    {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]

def front : (J → K) ⊗[K] (P → K) ≃ₗ[K] ((P × J) → K) :=
  (Cross.braid A hs U).trans (Cross.coord K P J)

def leftSlot (K P J : Type) [Field K] [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] :
    Slot K (J → K) (P × J → K) :=
  (Cross.rawLeft K J P).rotate (Cross.coord K P J).symm

def rightSlot (K J Y : Type) [Field K] [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] :
    Slot K (J → K) (J × Y → K) :=
  (Cross.rawRight K J Y).rotate (Cross.coord K J Y).symm

theorem rotate_back {T : Type} [AddCommGroup T] [Module K T] (B : Slot K (J → K) V)
    (e : W ≃ₗ[K] V) (l : V ≃ₗ[K] Z) (q : W →ₗ[K] T) (h : (B.rotate e).Descends q) :
    ((B.rotate l.symm).rotate (e.trans l)).Descends q := by
  intro m
  obtain ⟨r,hr⟩ := h m
  refine ⟨r,Eq.trans ?_ hr⟩
  apply congrArg q.comp
  apply LinearMap.ext
  intro z
  apply e.injective
  have hh := (B.rotate l.symm).rotate_apply (e.trans l) m z
  have ht := congrArg l.symm hh
  rw [Slot.rotate_apply]
  simpa only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Slot.rotate_apply] using ht

theorem front_descends (q : Matrix B P K) (C : Action t K B) (hq : State.good U C q) :
    ((leftSlot K P J).rotate (front A hs U)).Descends (Coev.left q.mulVecLin (J → K)) := by
  have linear : Cross.Linear U C q.mulVecLin := by
    intro h
    change q.mulVecLin.comp (U.mat h).mulVecLin = (C.mat h).mulVecLin.comp q.mulVecLin
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,hq]
  exact rotate_back (Cross.rawLeft K J P) (Cross.braid A hs U) (Cross.coord K P J)
    _ (Cross.quotient A hs U C linear)

def route : (P × Y → K) ⊗[K] (J → K) ≃ₗ[K] (J × (P × Y) → K) :=
  (Cross.braid A hs (U.tensor hx R)).symm.trans (Cross.coord K J (P × Y))

def rear (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Y → K)) :
    V ⊗[K] (W ⊗[K] (J → K)) →ₗ[K] (J × (P × Y) → K) :=
  (route A hs U R hx).toLinearMap.comp
    (((boxed i j).rTensor (J → K)).comp (TensorProduct.assoc K _ _ _).symm.toLinearMap)

theorem rear_inj (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Y → K))
    (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (rear A hs U R hx i j) :=
by
  have h : Function.Injective (boxed i j) :=
    (Cross.coord K P Y).injective.comp (f := TensorProduct.map i j) (tensor_inj hi hj)
  have k : Function.Injective ((boxed i j).rTensor (J → K)) := tensor_inj h Function.injective_id
  exact (route A hs U R hx).injective.comp
    (k.comp (TensorProduct.assoc K V W (J → K)).symm.injective)

theorem rear_preserves (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Y → K))
    (h : Admissible (U.tensor hx R) (boxed i j)) :
    (rightSlot K J (P × Y)).Preserves (rear A hs U R hx i j) := by
  intro m
  let k := (Cross.braid A hs (U.tensor hx R)).symm.toLinearMap.comp ((boxed i j).rTensor (J → K))
  obtain ⟨g,hg⟩ := (Cross.rawRight K J (P × Y)).preserves_iso k
    (slide A hs _ _ h) (TensorProduct.assoc K V W (J → K)).symm m
  refine ⟨g,LinearMap.ext fun z => (Cross.coord K J (P × Y)).symm.injective ?_⟩
  simp only [rightSlot,LinearMap.comp_apply,Slot.rotate_apply,rear,route,LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun hg z

theorem rear_shift (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Y → K)) (l : Z →ₗ[K] W) :
    (rear A hs U R hx i j).comp (TensorProduct.map LinearMap.id (TensorProduct.map l LinearMap.id)) =
      rear A hs U R hx i (j.comp l) := by
  apply LinearMap.ext
  intro z
  simp only [rear,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,← TensorProduct.map_map_assoc_symm,
    LinearMap.rTensor,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,boxed,
    LinearMap.comp_assoc,← TensorProduct.map_comp]

theorem rear_pre {X : Type} [AddCommGroup X] [Module K X]
    (i : V →ₗ[K] (P → K)) (j : W →ₗ[K] (Y → K)) (l : X →ₗ[K] V) :
    (rear A hs U R hx i j).comp (TensorProduct.map l LinearMap.id) =
      rear A hs U R hx (i.comp l) j := by
  apply LinearMap.ext
  intro z
  have id' : LinearMap.id (R := K) (M := W ⊗[K] (J → K)) =
      TensorProduct.map LinearMap.id LinearMap.id := TensorProduct.map_id.symm
  rw [LinearMap.comp_apply,id']
  simp only [rear,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,← TensorProduct.map_map_assoc_symm,
    LinearMap.rTensor,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,boxed,
    LinearMap.comp_assoc,← TensorProduct.map_comp]

end Site
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D T : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [AddCommGroup T] [Module F T]
local notation "cf" => Cross.coord F
local notation "tw" => relabel F

theorem shuffle_left (a : A → F) (b : B → F) (c : C → F) :
    tw (Equiv.prodAssoc A B C) (cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c)) =
      cf A (B × C) (a ⊗ₜ[F] cf B C (b ⊗ₜ[F] c)) := by
  funext ⟨i,j,k⟩
  change cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c) ((i,j),k) = _
  simp only [Cross.coord_tmul,mul_assoc]

theorem shuffle_right (a : A → F) (b : B → F) (c : C → F) :
    tw (Equiv.prodAssoc A B C).symm (cf A (B × C) (a ⊗ₜ[F] cf B C (b ⊗ₜ[F] c))) =
      cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c) := by
  exact (tw (Equiv.prodAssoc A B C)).symm_apply_eq.mpr (shuffle_left a b c).symm

theorem left_slot_act (b : B → F) (c : C → F) (f : Module.End F (C → F)) :
    (Site.leftSlot F B C).op f (cf B C (b ⊗ₜ[F] c)) = cf B C (b ⊗ₜ[F] f c) := by
  apply (cf B C).symm.injective
  rw [Site.leftSlot,LeanK6.Flag.TensorSlots.Slot.rotate_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.lTensor_tmul (B → F) f b c

theorem right_slot_act (a : A → F) (b : B → F) (f : Module.End F (A → F)) :
    (Site.rightSlot F A B).op f (cf A B (a ⊗ₜ[F] b)) = cf A B (f a ⊗ₜ[F] b) := by
  apply (cf A B).symm.injective
  rw [Site.rightSlot,LeanK6.Flag.TensorSlots.Slot.rotate_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.rTensor_tmul (B → F) f b a

theorem next_axis {S : LeanK6.Flag.TensorSlots.Slot F (B × C → F) T}
    {e : (A × B × C → F) ≃ₗ[F] T}
    (he : ∀ m l x, S.op m (e (cf A (B × C) (l ⊗ₜ[F] x))) = e (cf A (B × C) (l ⊗ₜ[F] m x)))
    (f : Module.End F (C → F)) (a : A × B → F) (c : C → F) :
    (S.through (Site.leftSlot F B C)).op f
      (e (tw (Equiv.prodAssoc A B C) (cf _ _ (a ⊗ₜ[F] c)))) =
      e (tw (Equiv.prodAssoc A B C) (cf _ _ (a ⊗ₜ[F] f c))) := by
  obtain ⟨z,rfl⟩ := (cf A B).surjective a
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,TensorProduct.add_tmul,h,k]
  | tmul l b =>
    rw [shuffle_left,shuffle_left]
    exact (he _ _ _).trans (by rw [left_slot_act])

theorem next_back {S : LeanK6.Flag.TensorSlots.Slot F (A × B → F) T}
    {e : ((A × B) × C → F) ≃ₗ[F] T}
    (he : ∀ m x r, S.op m (e (cf (A × B) C (x ⊗ₜ[F] r))) = e (cf (A × B) C (m x ⊗ₜ[F] r)))
    (f : Module.End F (A → F)) (a : A → F) (c : B × C → F) :
    (S.through (Site.rightSlot F A B)).op f
      (e (tw (Equiv.prodAssoc A B C).symm (cf _ _ (a ⊗ₜ[F] c)))) =
      e (tw (Equiv.prodAssoc A B C).symm (cf _ _ (f a ⊗ₜ[F] c))) := by
  obtain ⟨z,rfl⟩ := (cf B C).surjective c
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,TensorProduct.tmul_add,h,k]
  | tmul b r =>
    rw [shuffle_right,shuffle_right]
    exact (he _ _ _).trans (by rw [right_slot_act])
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
    {x : LeanK6.GroundField.Slot ι → K}
    {n : ℕ} (U : Fin n → Double.Letter.{0} t x)
    {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    {s : ι → ι → K} (A : Coaction x J) (hs : ReverseLaw t x s)
    (Q : Action t K P) (hx : Valid t x)

abbrev shield (P : Type) [Fintype P] [DecidableEq P] (i : Fin n) :=
  (1 : Matrix P P K) ⊗ₖ (Double.insertCell U i * Double.removeCell U i)

theorem shield_entry {V : Type} [AddCommGroup V] [Module K V] (k : Fin n)
    (e : V →ₗ[K] ((U k).V → K)) (i : Fin n) :
    ((shield U P i).mulVecLin.comp
      (boxed LinearMap.id ((Double.insertCell U k).mulVecLin.comp e))) =
      if k = i then boxed LinearMap.id ((Double.insertCell U k).mulVecLin.comp e) else 0 := by
  by_cases h : k = i
  · subst k
    rw [ite_eq_left rfl]
    apply TensorProduct.ext'
    intro a z
    simp only [LinearMap.comp_apply,boxed,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
      Matrix.mulVecLin_apply,Regular.kronecker_vector,Matrix.one_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_assoc,cell_same,Matrix.mul_one]
  · rw [ite_eq_right h]
    apply TensorProduct.ext'
    intro a z
    simp only [LinearMap.comp_apply,boxed,TensorProduct.map_tmul,LinearEquiv.coe_toLinearMap,
      Matrix.mulVecLin_apply,Regular.kronecker_vector,Matrix.one_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_assoc,cell_diff U i k h,Matrix.mul_zero,Matrix.zero_mulVec,
      TensorProduct.tmul_zero,map_zero,LinearMap.zero_apply]

local notation "R" => Double.Letter.R (State.sumWord U)
local notation "A₀" => Action.tensor hx Q R

def detector (i : Fin n) : Matrix (J × P × (State.sumWord U).V) (J × P × (State.sumWord U).V) K :=
  inverseCross A A₀ s * ((shield U P i) ⊗ₖ (1 : Matrix J J K)) * cross A A₀

theorem det_route (i : Fin n) (z : ((P × (State.sumWord U).V) → K) ⊗[K] (J → K)) :
    (detector U A (s := s) Q hx i).mulVecLin (route A hs Q R hx z) =
    route A hs Q R hx ((shield U P i).mulVecLin.rTensor (J → K) z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h g => simp only [map_add,h,g]
  | tmul a y =>
    let B := Cross.coord K (P × (State.sumWord U).V) J
    have hh (v) : route A hs Q R hx v = inverseCross A A₀ s *ᵥ B v := by
      simp only [route,Cross.braid,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
        LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
      rfl
    rw [detector,Matrix.mulVecLin_apply,hh,hh,Matrix.mulVec_mulVec,Matrix.mul_assoc,
      inverse_right A A₀ hs,Matrix.mul_one,← Matrix.mulVec_mulVec,Regular.kronecker_vector,
      Matrix.one_mulVec,LinearMap.rTensor_tmul,Matrix.mulVecLin_apply]
theorem det_rear {V : Type} [AddCommGroup V] [Module K V] (k : Fin n)
    (e : V →ₗ[K] ((U k).V → K)) (i : Fin n)
    (z : (P → K) ⊗[K] (V ⊗[K] (J → K))) :
    (detector U A (s := s) Q hx i).mulVecLin
      (rear A hs Q R hx LinearMap.id ((Double.insertCell U k).mulVecLin.comp e) z) =
      if k = i then rear A hs Q R hx LinearMap.id ((Double.insertCell U k).mulVecLin.comp e) z else 0 := by
  simp only [rear,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [det_route,← LinearMap.comp_apply,← LinearMap.rTensor_comp,shield_entry]
  split
  · rfl
  · simp [LinearMap.rTensor,TensorProduct.map_zero_left]

end Site
end LeanK6.Flag.TensorSlots

end

/-! A whole right crossing moves J past P* and Ξ together. This leaves
all the powers contiguous and allows one projection at the last level. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [Nonempty B] {q : Matrix B P K} {g : Matrix P B K} {hg : q * g = 1}
    {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    {n : ℕ} {ρ : ℝ}

def arm (J : Type) [AddCommGroup J] [Module K J] (hg : q * g = 1) (i : ℕ) :
    (P → K) ⊗[K] ((((site hg).power i).U) ⊗[K] J) →ₗ[K]
      (P → K) ⊗[K] ((((site hg).power i).V) ⊗[K] J) :=
  TensorProduct.map LinearMap.id (TensorProduct.map ((site hg).power i).j LinearMap.id)

theorem arm_inj (J : Type) [AddCommGroup J] [Module K J] (hg : q * g = 1) (i : ℕ) :
    Function.Injective (arm J hg i) :=
  tensor_inj Function.injective_id (tensor_inj ((site hg).power i).mono Function.injective_id)

structure Gate (hg : q * g = 1) (n : ℕ) (ρ : ℝ) (E F D J : Type)
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J] where
  A : Slot K D E
  B' : Slot K J F
  front : D ⊗[K] (P → K) ≃ₗ[K] E
  descend : (A.rotate front).Descends (Coev.left q.mulVecLin D)
  body : ∀ i : ℕ, (P → K) ⊗[K] ((((site hg).power i).V) ⊗[K] J) →ₗ[K] F
  inj : ∀ i < n, Function.Injective (body i)
  summand : ∀ i < n, B'.Preserves (body i)
  vertical : ∀ i < n, B'.Preserves ((body i).comp
    (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin ((((site hg).power i).V) ⊗[K] J)))
  dimension : (∑ i : Fin n, finrank K ((P → K) ⊗[K] (((site hg).power i.val).V ⊗[K] J))) =
    finrank K F
  active : ∀ i < n, B'.Preserves ((body i).comp (arm J hg i))
  deeper : ∀ i < n, B'.Preserves (((body i).comp (arm J hg i)).comp
    (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin ((((site hg).power i).U) ⊗[K] J)))
  detect : Fin n → End K F
  fix : ∀ i : Fin n, ∀ x, detect i (body i.val x) = body i.val x
  miss : ∀ i k : Fin n, k ≠ i → ∀ x, detect i (body k.val x) = 0
  size : (Fintype.card P : ℝ) * finrank K F ≤ (finrank K J : ℝ) * ρ

namespace Gate
variable (G : Gate hg n ρ E F D J)

def entry (i : ℕ) := (G.body i).comp (arm J hg i)

theorem entry_inj (i : ℕ) (hi : i < n) : Function.Injective (G.entry i) :=
  (G.inj i hi).comp (arm_inj J hg i)

abbrev U (hg : q * g = 1) (J : Type) [AddCommGroup J] [Module K J] (i : ℕ) :=
  ((site hg).power i).U ⊗[K] J

theorem choose (i : ℕ) : ∃ C : Slot K J ((P → K) ⊗[K] U hg J i), i < n →
    C.Preserves (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin (U hg J i)) ∧
      ∀ f x, G.B'.op f (G.entry i x) = G.entry i (C.op f x) := by
  by_cases h : i < n
  · obtain ⟨C,hC,hx⟩ := G.B'.carry (G.entry i) (G.entry_inj i h) _ (G.active i h) (G.deeper i h)
    exact ⟨C,fun _ => ⟨hC,hx⟩⟩
  · exact ⟨((Slot.idSlot K J).addLeft ((site hg).power i).U).addLeft _,fun a => (h a).elim⟩

abbrev Y (hg : q * g = 1) (J : Type) [AddCommGroup J] [Module K J] (i : ℕ) :=
  ((site hg).power i).V ⊗[K] J

theorem ambient (i : ℕ) : ∃ C : Slot K J ((P → K) ⊗[K] Y hg J i), i < n →
    C.Preserves (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin (Y hg J i)) ∧
      ∀ f x, G.B'.op f (G.body i x) = G.body i (C.op f x) := by
  by_cases h : i < n
  · obtain ⟨C,hC,hx⟩ := G.B'.carry (G.body i) (G.inj i h) _ (G.summand i h) (G.vertical i h)
    exact ⟨C,fun _ => ⟨hC,hx⟩⟩
  · exact ⟨((Slot.idSlot K J).addLeft ((site hg).power i).V).addLeft _,fun a => (h a).elim⟩

variable [FiniteDimensional K J]

def letter : Letter q n ρ E F D J where
  A := G.A
  B' := G.B'
  front := G.front
  front_action := G.A.rotate G.front
  front_op m x := (G.A.rotate_apply G.front m x).symm
  descend := G.descend
  U := U hg J
  C i := (G.choose i).choose
  preserve i hi := ((G.choose i).choose_spec hi).1
  step i := (TensorProduct.assoc K (Fiber q K K) ((site hg).power i).U J).trans
    (TensorProduct.comm K _ _)
  size := by
    change (Fintype.card P : ℝ) * finrank K F ≤ (finrank K (K ⊗[K] J) : ℝ) * ρ
    rw [finrank_tensorProduct,finrank_self,one_mul]
    exact G.size
  enter := G.entry
  inj := G.entry_inj
  natural i hi := ((G.choose i).choose_spec hi).2
  detect := G.detect
  wholeSpace := Y hg J
  slot i := (G.ambient i).choose
  vertical i hi := ((G.ambient i).choose_spec hi).1
  body := G.body
  bodyInj := G.inj
  bodyNat i hi := ((G.ambient i).choose_spec hi).2
  fix := G.fix
  orth := G.miss
  dimension := G.dimension
  inc i := ((site hg).power i).j.rTensor J
  mono i := tensor_inj ((site hg).power i).mono Function.injective_id
  factor _ _ _ := rfl

end Gate
end LeanK6.Flag.TensorSlots

end
