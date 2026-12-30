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

public import LeanK6.TensorNorms.Filtrations.Exterior

@[expose] public section

noncomputable section
set_option maxHeartbeats 215000
set_option synthInstance.maxHeartbeats 47000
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter

def panel (P : Type) (l : U) (r : V) : ((P → K) ⊗[K] (P → K)) →ₗ[K] Total K U V P :=
  TensorProduct.map (TensorProduct.mk K U (P → K) l) ((TensorProduct.mk K (P → K) V).flip r)

theorem panel_pure (l : U) (r : V) (x y : P → K) :
    panel P l r (x ⊗ₜ[K] y) = (l ⊗ₜ[K] x) ⊗ₜ[K] (y ⊗ₜ[K] r) := rfl

def coil (K P : Type) [Field K] [Fintype P] [DecidableEq P] : (P → K) ⊗[K] (P → K) :=
  ∑ j, (Pi.basisFun K P j) ⊗ₜ[K] (Coev.dualModel K P ((Pi.basisFun K P).dualBasis j))

theorem panel_coil (P : Type) [Fintype P] [DecidableEq P] (l : U) (r : V) :
    ins K P U V (l ⊗ₜ[K] r) = panel P l r (coil K P) := by
  rw [ins,Coev.insert_pure,coil,map_sum]
  rfl

theorem panel_extend (l : U) (r : V) (x : Total K K K P) :
    Factors.extend (Factors.point K U l) (Factors.point K V r) x =
      panel P l r (TensorProduct.congr (TensorProduct.lid K (P → K)) (TensorProduct.rid K (P → K)) x) := by
  have hl : TensorProduct.map (Factors.point K U l) (@LinearMap.id K (P → K) _ _ _) =
      (TensorProduct.mk K U (P → K) l).comp (TensorProduct.lid K _).toLinearMap := by
    apply TensorProduct.ext'
    intro a p
    rw [TensorProduct.map_tmul,LinearMap.id_apply,Factors.point_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,TensorProduct.lid_tmul,TensorProduct.mk_apply,TensorProduct.smul_tmul]
  have hr : TensorProduct.map (@LinearMap.id K (P → K) _ _ _) (Factors.point K V r) =
      ((TensorProduct.mk K (P → K) V).flip r).comp (TensorProduct.rid K _).toLinearMap := by
    apply TensorProduct.ext'
    intro p a
    change TensorProduct.map _ _ (p ⊗ₜ[K] a) = (TensorProduct.rid K _ (p ⊗ₜ[K] a)) ⊗ₜ[K] r
    rw [TensorProduct.map_tmul,LinearMap.id_apply,Factors.point_apply,TensorProduct.rid_tmul,
      TensorProduct.smul_tmul]
  rw [Factors.extend,hl,hr,TensorProduct.map_comp]
  rfl

theorem panel_view [FiniteDimensional K U] [FiniteDimensional K V] (hg : q * g = 1)
    (l : U) (r : V) (x : Fiber q K K) :
    underlying q U V (Factors.equivalence q (finBasis K U) (finBasis K V) ((l ⊗ₜ[K] r) ⊗ₜ[K] x)) =
      panel P l r ((site hg).j x) := by
  change underlying q U V (Factors.place q U V _) = _
  rw [Factors.place_pure,Factors.view_carry,panel_extend]
  rfl

theorem tower_panel {L : Type} [AddCommGroup L] [Module K L] [FiniteDimensional K L]
    {R : ℕ → Type} [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)] [∀ i, FiniteDimensional K (R i)]
    (E : ∀ i, R (i+1) ≃ₗ[K] R i ⊗[K] Fiber q K K) (hg : q * g = 1) (i : ℕ)
    (l : L) (r : R i) (x : Fiber q K K) (y : R (i+1)) (hy : E i y = r ⊗ₜ[K] x) :
    underlying q L (R i) (Tower.shift E L i (l ⊗ₜ[K] y)) = panel P l r ((site hg).j x) := by
  have eq := Tower.reassoc (S := ↥(Fiber q K K)) (V := ↥(Fiber q L (R i)))
    (E i) (Factors.equivalence q (finBasis K L) (finBasis K (R i))) l r x
  rw [(E i).symm_apply_eq.mpr hy.symm] at eq
  exact (congrArg (underlying q L (R i)) eq).trans (panel_view hg l r x)

theorem panel_shift (i : ℕ) (l : L S D) (x : Fiber q K K) (v : ((site hg).power i).U)
    (j : J) (r : S.B.columns) :
    underlying q (L S D) ((t).R S i) (Tower.shift ((t).shift S) (L S D) i
      (l ⊗ₜ[K] (((x ⊗ₜ[K] v) ⊗ₜ[K] j) ⊗ₜ[K] r))) =
    panel P l ((v ⊗ₜ[K] j) ⊗ₜ[K] r) ((site hg).j x) := by
  exact tower_panel ((t).shift S) hg i l ((v ⊗ₜ[K] j) ⊗ₜ[K] r) x _ (G.shift_at S i x v j r)

end Gate
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 215000
set_option synthInstance.maxHeartbeats 47000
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter

def reach (i : ℕ) : Total K (L S D) ((t).R S i) P →ₗ[K] S.V ⊗[K] S.W :=
  (TensorProduct.congr ((t).left S) S.B.factor).toLinearMap.comp
    (TensorProduct.map LinearMap.id ((t).j S i))

theorem reach_eval (i : ℕ) (z : Total K (L S D) ((t).R S i) P) :
    (t).restricted S i z = S.a (G.reach S i z) := rfl

theorem left_at (d : D) (l : S.A.columns) (x : P → K) :
    (t).left S ((d ⊗ₜ[K] l) ⊗ₜ[K] x) = l.val (G.front (d ⊗ₜ[K] x)) := rfl

theorem right_at (i : ℕ) (y : P → K) (v : ((site hg).power i).U) (j : J) (r : S.B.columns) :
    S.B.factor ((t).j S i (y ⊗ₜ[K] ((v ⊗ₜ[K] j) ⊗ₜ[K] r))) =
      r.val (G.body i (y ⊗ₜ[K] ((((site hg).power i).j v) ⊗ₜ[K] j))) := rfl

theorem reach_at (i : ℕ) (l : S.A.columns) (r : S.B.columns) (d : D) (v : ((site hg).power i).U)
    (j : J) (z : (P → K) ⊗[K] (P → K)) :
    G.reach S i (panel P (d ⊗ₜ[K] l) ((v ⊗ₜ[K] j) ⊗ₜ[K] r) z) =
      S.fold (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K]
        G.room i (d ⊗ₜ[K] ((z ⊗ₜ[K] ((site hg).power i).j v) ⊗ₜ[K] j))) := by
  let a := ((TensorProduct.mk K ((P → K) ⊗[K] (P → K)) _).flip (((site hg).power i).j v))
  let c := ((TensorProduct.mk K _ _).flip j).comp a
  let f := (G.room i).comp ((TensorProduct.mk K _ _ d).comp c)
  let k := S.fold.toLinearMap.comp ((TensorProduct.mk K _ _ (S.split.symm (l ⊗ₜ[K] r))).comp f)
  suffices he : (G.reach S i).comp (panel P (d ⊗ₜ[K] l) ((v ⊗ₜ[K] j) ⊗ₜ[K] r)) = k from
    LinearMap.congr_fun he z
  apply TensorProduct.ext'
  intro x y
  rfl
end Gate
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 215000
set_option synthInstance.maxHeartbeats 47000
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter

theorem on_words {A : Type} [AddCommGroup A] [Module K A]
    (f h : S.Out ⊗[K] Word K D J V →ₗ[K] A)
    (he : ∀ l r d v j,
      f (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] (v ⊗ₜ[K] j))) =
      h (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] (v ⊗ₜ[K] j)))) :
    f = h := by
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x,rfl⟩ := S.split.symm.surjective x
  induction x using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add,TensorProduct.add_tmul,a,b]
  | tmul l r =>
    induction y using TensorProduct.inductionOn with
    | add _ _ a b => simp only [TensorProduct.tmul_add,map_add,a,b]
    | tmul d z =>
      induction z using TensorProduct.inductionOn with
      | add _ _ a b => simp only [TensorProduct.tmul_add,map_add,a,b]
      | tmul v j => exact he l r d v j

theorem on_pairs {A : Type} [AddCommGroup A] [Module K A]
    (f h : S.Out ⊗[K] Word K D J (U ⊗[K] V) →ₗ[K] A)
    (he : ∀ l r d u v j,
      f (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] ((u ⊗ₜ[K] v) ⊗ₜ[K] j))) =
      h (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] ((u ⊗ₜ[K] v) ⊗ₜ[K] j)))) :
    f = h := by
  apply on_words
  intro l r d z j
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,a,b]
  | tmul u v => exact he l r d u v j

def dropOne (hg : q * g = 1) (i : ℕ) : ((site hg).power (i+1)).U →ₗ[K] ((site hg).power i).U :=
  (TensorProduct.lid K _).toLinearMap.comp (TensorProduct.map (Factors.ell q) LinearMap.id)

theorem drop_at (hg : q * g = 1) (i : ℕ) (x : Fiber q K K) (v : ((site hg).power i).U) :
    dropOne hg i (x ⊗ₜ[K] v) = Factors.ell q x • v := rfl

def foldAll (hg : q * g = 1) : ∀ i : ℕ, ((site hg).power i).U →ₗ[K] K
  | 0 => LinearMap.id
  | i+1 => (foldAll hg i).comp (dropOne hg i)

end Gate
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 53000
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter


def joinAt (hg : q * g = 1) (i : ℕ) :
    ((site hg).power i).V →ₗ[K] ((site hg).power (i+1)).V :=
  TensorProduct.mk K _ _ (coil K P)

def chart (i : ℕ) : S.Out ⊗[K] Word K D J ((site hg).power (i+1)).V →ₗ[K] S.V ⊗[K] S.W :=
  S.fold.toLinearMap.comp (TensorProduct.map LinearMap.id (G.room i))

theorem chart_at (i : ℕ) (l : S.A.columns) (r : S.B.columns) (d : D)
    (v : ((site hg).power (i+1)).V) (j : J) :
    G.chart S i (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] (v ⊗ₜ[K] j))) =
      S.fold (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] G.room i (d ⊗ₜ[K] (v ⊗ₜ[K] j))) := by
  rw [chart,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_toLinearMap]

theorem insert_eq (i : ℕ) :
    (G.reach S i).comp ((ins K P (L S D) ((t).R S i)).comp
      (deck S D J ((site hg).power i).U).toLinearMap) =
    (G.chart S i).comp (TensorProduct.map LinearMap.id
      (inside D J ((joinAt hg i).comp ((site hg).power i).j))) := by
  apply on_words
  intro l r d v j
  have h := panel_coil (K := K) P (d ⊗ₜ[K] l) ((v ⊗ₜ[K] j) ⊗ₜ[K] r)
  exact (congrArg (G.reach S i) h).trans (G.reach_at S i l r d v j (coil K P))

def unfoldShift (i : ℕ) : Space S D J ((site hg).power (i+1)).U →ₗ[K]
    Total K (L S D) ((t).R S i) P :=
  (underlying q (L S D) ((t).R S i)).comp
    (Tower.shift ((t).shift S) (L S D) i).toLinearMap

theorem shift_eq (i : ℕ) :
    (G.reach S i).comp ((G.unfoldShift S i).comp
      (deck S D J ((site hg).power (i+1)).U).toLinearMap) =
    (G.chart S i).comp (TensorProduct.map LinearMap.id
      (inside D J ((site hg).power (i+1)).j)) := by
  apply on_pairs (U := (site hg).U) (V := ((site hg).power i).U)
  intro l r d x v j
  have hh := G.panel_shift S i (d ⊗ₜ[K] l) x v j r
  exact (congrArg (G.reach S i) hh).trans (G.reach_at S i l r d v j ((site hg).j x))

end Gate
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 53000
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter


theorem map_onto {A : Type} [AddCommGroup A] [Module K A] (f : U →ₗ[K] V) (h : W →ₗ[K] A)
    (hf : Function.Surjective f) (hh : Function.Surjective h) :
    Function.Surjective (TensorProduct.map f h) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ a b =>
    obtain ⟨x,hx⟩ := a
    obtain ⟨y,hy⟩ := b
    exact ⟨x+y,by rw [map_add,hx,hy]⟩
  | tmul v a =>
    obtain ⟨x,rfl⟩ := hf v
    obtain ⟨y,rfl⟩ := hh a
    exact ⟨x ⊗ₜ[K] y,TensorProduct.map_tmul _ _ _ _⟩

theorem inside_onto (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (f : U →ₗ[K] V) (hf : Function.Surjective f) : Function.Surjective (inside D J f) :=
  map_onto (@LinearMap.id K D _ _ _) (TensorProduct.map f (@LinearMap.id K J _ _ _))
    Function.surjective_id (map_onto _ _ hf Function.surjective_id)

theorem inside_mono (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (f : U →ₗ[K] V) (hf : Function.Injective f) : Function.Injective (inside D J f) :=
  tensor_inj (f := @LinearMap.id K D _ _ _)
    (g := TensorProduct.map f (@LinearMap.id K J _ _ _))
    Function.injective_id (tensor_inj hf Function.injective_id)

theorem drop_onto (hg : q * g = 1) (i : ℕ) : Function.Surjective (dropOne hg i) := by
  obtain ⟨a,_,ha⟩ := Site.input hg g 1 (by rw [one_smul,hg])
  intro v
  exact ⟨a ⊗ₜ[K] v,(drop_at hg i a v).trans (by rw [ha,one_smul])⟩

theorem fold_onto (hg : q * g = 1) (i : ℕ) : Function.Surjective (foldAll hg i) := by
  induction i with
  | zero => exact Function.surjective_id
  | succ i ih => exact ih.comp (drop_onto hg i)

def exitMap (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) (f : U →ₗ[K] S.Out) :
    U ⊗[K] Word K D J ((site hg).power i).U →ₗ[K] Space S D J K :=
  (deck S D J K).toLinearMap.comp (TensorProduct.map f (inside D J (foldAll hg i)))

theorem exit_onto (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) (f : U →ₗ[K] S.Out) (hf : Function.Surjective f) :
    Function.Surjective (exitMap S D J hg i f) :=
  (deck S D J K).surjective.comp (map_onto _ _ hf (inside_onto _ _ _ (fold_onto hg i)))

theorem exit_succ (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) (f : U →ₗ[K] S.Out) :
    exitMap S D J hg (i+1) f =
    (exitMap S D J hg i f).comp (TensorProduct.map LinearMap.id (inside D J (dropOne hg i))) := by
  rw [exitMap,exitMap,LinearMap.comp_assoc,← TensorProduct.map_comp,LinearMap.comp_id,
    inside_comp,foldAll]

theorem exit_outer (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) (f : U →ₗ[K] S.Out) :
    exitMap S D J hg i f =
    (exitMap S D J hg i LinearMap.id).comp (TensorProduct.map f LinearMap.id) := by
  rw [exitMap,exitMap,LinearMap.comp_assoc,← TensorProduct.map_comp,LinearMap.id_comp,LinearMap.comp_id]

end Gate
end LeanK6.Flag.TensorSlots

end
