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

public import LeanK6.TensorNorms.FusionNorms.Duals
public import LeanK6.TensorNorms.TensorWords.Assembly
public import LeanK6.TensorNorms.FiniteSubsets.Words
public import Mathlib.CategoryTheory.Retract

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Fusion categories K, words in the simple objects and dominant functors -/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 140000

namespace LeanK6.Statements.Fusion
open CategoryTheory MonoidalCategory Matrix Module Limits
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.Flag.TensorSlots LeanK6.Simple LeanK6.Exhaust
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

universe v u

/-- A complete set of representatives X_i, i ∈ S, of the simple objects of a split semisimple
category over L with finitely many simple objects: End(X_i) = L, Hom(X_i,X_j) = 0 for i ≠ j,
and every object is a finite direct sum of the X_i. -/
structure Simples (L : Type) [Field L] (𝒦 : Type u) [Category.{v} 𝒦] [Preadditive 𝒦] [Linear L 𝒦]
    (S : Type) [Fintype S] where
  obj : Fus.Labels S 𝒦
  nonzero : ∀ i, 𝟙 (obj i) ≠ 0
  scalar : ∀ i (f : obj i ⟶ obj i), ∃ c : L, f = c • 𝟙 (obj i)
  distinct : ∀ i j, i ≠ j → ∀ f : obj i ⟶ obj j, f = 0
  split : ∀ X : 𝒦, ∃ (m : S → ℕ) (e : ∀ i, Fin (m i) → (obj i ⟶ X))
    (q : ∀ i, Fin (m i) → (X ⟶ obj i)), ∑ i, ∑ a, q i a ≫ e i a = 𝟙 X

variable {L H ι : Type} [Field L] [Ring H] [HopfAlgebra L H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} {b : Basis ι L H} {hb : Fits b t}
  {𝒦 : Type u} [Category.{v} 𝒦]

/-- F is dominant: every object of C is a direct summand of F(X) for some X in K. -/
def Dominant (F : 𝒦 ⥤ Center (RepCat L H)) : Prop :=
  ∀ Y : RepCat L H, ∃ X : 𝒦, Nonempty (Retract Y ((F ⋙ Center.forget (RepCat L H)).obj X))

variable [Preadditive 𝒦] [Linear L 𝒦] {S : Type} [Fintype S]

inductive Expression (I : Type 1) where
  | atom (a : I)
  | unit
  | tensor (x y : Expression I)
  | dual (x : Expression I)
  | sum {n : ℕ} (u : Fin n → Expression I)

def Expression.obj {I : Type 1} (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))
    (A : I → Letter.{0} t (read b)) (hb : Fits b t) : Expression I → Letter.{0} t (read b)
  | .atom i => A i
  | .unit => Simple.unit b hb
  | .tensor u v => Simple.tensor b hb (u.obj hs A hb) (v.obj hs A hb)
  | .dual u => Simple.dual b hb hs (u.obj hs A hb)
  | .sum u => LeanK6.Flag.TensorSlots.State.sumWord fun i => (u i).obj hs A hb

/-- The object of K given by a word in the simple objects, their tensor products, duals and
finite direct sums. -/
def Simples.word [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] (T : Simples L 𝒦 S)
    (D : TwoSided 𝒦) : Expression T.obj.Index → 𝒦
  | .atom i => T.obj.obj i
  | .unit => 𝟙_ 𝒦
  | .tensor u v => T.word D u ⊗ T.word D v
  | .dual u => D.dual (T.word D u)
  | .sum u => ⨁ fun i => T.word D (u i)

section Sum
variable {F : 𝒦 ⥤ Center (RepCat L H)} [(F ⋙ Center.forget (RepCat L H)).Additive]

omit [Linear L 𝒦] in
theorem mapMat_zero (X Y : 𝒦) : mapMat b hb F (0 : X ⟶ Y) = 0 :=
  congrArg RepCat.mat ((F ⋙ Center.forget (RepCat L H)).map_zero X Y)

omit [Linear L 𝒦] in
theorem mapMat_sum {X Y : 𝒦} {I : Type} (s : Finset I) (f : I → (X ⟶ Y)) :
    mapMat b hb F (∑ i ∈ s, f i) = ∑ i ∈ s, mapMat b hb F (f i) :=
  (congrArg RepCat.mat ((F ⋙ Center.forget (RepCat L H)).map_sum f s)).trans
    (RepCat.mat_sum s fun i => (F ⋙ Center.forget (RepCat L H)).map (f i))

omit [Linear L 𝒦] [Preadditive 𝒦] [(F ⋙ Center.forget (RepCat L H)).Additive] in
theorem mapMat_comp {X Y Z : 𝒦} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapMat b hb F (f ≫ g) = mapMat b hb F g * mapMat b hb F f := by rw [mapMat,F.map_comp]; rfl

omit [Linear L 𝒦] [Preadditive 𝒦] [(F ⋙ Center.forget (RepCat L H)).Additive] in
theorem mapMat_id (X : 𝒦) : mapMat b hb F (𝟙 X) = 1 := by rw [mapMat,F.map_id]; rfl

variable [HasFiniteBiproducts 𝒦] {n : ℕ} {X : Fin n → 𝒦} {U : Fin n → Letter.{0} t (read b)}
  (e : ∀ i, LeanK6.Simple.Iso (img b hb F (X i)) (U i))

/-- F(X₁ ⊕ … ⊕ Xₙ) is a direct sum in Z(C). -/
def sumParts : LeanK6.AllWords.Assembly (img b hb F (⨁ X)) U where
  inc i := mapMat b hb F (biproduct.ι X i) * (e i).g
  proj i := (e i).f * mapMat b hb F (biproduct.π X i)
  hi i := Maps.comp (center_maps b hb _) (e i).hg
  hp i := Maps.comp (e i).hf (center_maps b hb _)
  same i := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (mapMat b hb F _),← mapMat_comp,
      biproduct.ι_π_self,mapMat_id,Matrix.one_mul,(e i).fg]
  off i j h := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (mapMat b hb F _),← mapMat_comp,
      biproduct.ι_π_ne _ h,mapMat_zero,Matrix.zero_mul,Matrix.mul_zero]
  total := by
    refine Eq.trans ?_ (((mapMat_sum (b := b) (hb := hb) (F := F) Finset.univ
      fun i => biproduct.π X i ≫ biproduct.ι X i).symm.trans
        (congrArg (mapMat b hb F) (biproduct.total (f := X)))).trans (mapMat_id _))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (e i).g,(e i).gf,Matrix.one_mul,mapMat_comp]

def isoS : LeanK6.Simple.Iso (img b hb F (⨁ X)) (LeanK6.Flag.TensorSlots.State.sumWord U) :=
  (sumParts e).iso

omit [Linear L 𝒦] in
theorem val_ι (i : Fin n) : val (e i) (isoS e) (biproduct.ι X i) = insertCell U i :=
  (Matrix.mul_assoc _ _ _).trans ((sumParts e).out_inc i)

omit [Linear L 𝒦] in
theorem val_π (i : Fin n) : val (isoS e) (e i) (biproduct.π X i) = removeCell U i :=
  (sumParts e).proj_back i
end Sum

section Interpret
variable [MonoidalCategory 𝒦] [HasFiniteBiproducts 𝒦] (T : Simples L 𝒦 S) (D : TwoSided 𝒦)
  (F : 𝒦 ⥤ Center (RepCat L H)) [F.Monoidal] [(F ⋙ Center.forget (RepCat L H)).Additive]
  (hs : Function.Involutive (HopfAlgebra.antipode L (A := H)))

variable (b hb) in
/-- The images of the simple objects of K. -/
abbrev Simples.letters : Fus.Labels S (Letter.{0} t (read b)) :=
  ⟨T.obj.Index,fun a => img b hb F (T.obj.obj a),T.obj.simple⟩

/-- A Yetter–Drinfeld module with an isomorphism to the image of a word. -/
structure Model (U : Letter.{0} t (read b)) where
  word : Expression T.obj.Index
  e : LeanK6.Simple.Iso (img b hb F (T.word D word)) U

variable {T D F}
namespace Model
variable {U V : Letter.{0} t (read b)}

def tensor (m : Model (hb := hb) T D F U) (m' : Model (hb := hb) T D F V) :
    Model (hb := hb) T D F (Letter.tensor b hb (read_valid b hb) U V) :=
  ⟨m.word.tensor m'.word,isoT m.e m'.e⟩
def dual (m : Model (hb := hb) T D F U) :
    Model (hb := hb) T D F (LeanK6.Flag.TensorSlots.State.contra b hb hs U) :=
  ⟨m.word.dual,D.isoD hs m.e⟩
def sum {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (m : ∀ i, Model (hb := hb) T D F (U i)) :
    Model (hb := hb) T D F (LeanK6.Flag.TensorSlots.State.sumWord U) :=
  ⟨.sum fun i => (m i).word,isoS fun i => (m i).e⟩

variable (T D F) in
/-- The word and the isomorphism given by a tensor expression. -/
def interpret : {U : Letter.{0} t (read b)} → Fus.Form b hb (T.letters b hb F) U →
    Model (hb := hb) T D F U
  | _, .named i => ⟨.atom i,LeanK6.Simple.Iso.refl _⟩
  | _, .unit => ⟨.unit,isoU⟩
  | _, .tensor u v => (interpret u).tensor (interpret v)
  | _, .dual hs u => (interpret u).dual hs
  | _, .sum u => sum fun i => interpret (u i)
end Model

variable (T D F b hb)
/-- Coordinates of the image of a word. -/
def coords : (w : Expression T.obj.Index) → LeanK6.Simple.Iso (img b hb F (T.word D w))
    (Expression.obj hs (T.letters b hb F).obj hb w)
  | .atom _ => LeanK6.Simple.Iso.refl _
  | .unit => isoU
  | .tensor u v => isoT (coords u) (coords v)
  | .dual u => D.isoD hs (coords u)
  | .sum u => isoS fun i => coords (u i)

def wform : (w : Expression T.obj.Index) → Fus.Form b hb (T.letters b hb F) (Expression.obj hs (T.letters b hb F).obj hb w)
  | .atom i => Fus.Form.named (b := b) (hb := hb) (Λ := T.letters b hb F) i
  | .unit => .unit
  | .tensor u v => (wform u).tensor (wform v)
  | .dual u => (wform u).dual hs
  | .sum u => .sum fun i => wform (u i)

theorem interpret_wform (w : Expression T.obj.Index) :
    Model.interpret T D F (wform b hb T F hs w) = ⟨w,coords b hb T D F hs w⟩ := by
  induction w with
  | atom i => rfl
  | unit => rfl
  | tensor u v hu hv =>
    change (Model.interpret T D F (wform b hb T F hs u)).tensor
      (Model.interpret T D F (wform b hb T F hs v)) = _
    rw [hu,hv]; rfl
  | dual u h =>
    change (Model.interpret T D F (wform b hb T F hs u)).dual hs = _
    rw [h]; rfl
  | sum u ih =>
    change Model.sum (fun i => Model.interpret T D F (wform b hb T F hs (u i))) = _
    rw [funext ih]; rfl
end Interpret
end LeanK6.Statements.Fusion
