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

public import LeanK6.TensorNorms.Filtrations.UniformProjection

@[expose] public section

/-!
# Uniform projection for a submodule of an arbitrary split action

The representation H → End(W) is given in split coordinates, by the actions of the
matrix blocks. Intertwining and stability are expressed on the underlying vector
spaces.
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal Module

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {W E : Type} [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
variable {a : E → WithTop ℝ} {op : E →ₗ[K] (W →ₗ[K] W)} {γ : WithTop ℝ}
variable {ι : Type} [Fintype ι] {S : ι → Type}
variable [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]

/-- The actions of the individual matrix blocks. -/
structure SplitAct (K : Type) [Field K] (S : ι → Type)
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    (W : Type) [AddCommGroup W] [Module K W] where
  act : ∀ j, (S j →ₗ[K] S j) →ₗ[K] (W →ₗ[K] W)
  unit : ∑ j, act j LinearMap.id = LinearMap.id
  times : ∀ j f g x, act j f (act j g x) = act j (f.comp g) x
  orth : ∀ i j, i ≠ j → ∀ f g x, act i f (act j g x) = 0

namespace SplitAct
variable (A : SplitAct K S W) (U : Submodule K W)

def Stable : Prop := ∀ j f x, x ∈ U → A.act j f x ∈ U

def columns (j : ι) : Submodule K (S j →ₗ[K] W) where
  carrier := {f | (∀ x, f x ∈ U) ∧
    ∀ (m : S j →ₗ[K] S j) (x : S j), A.act j m (f x) = f (m x)}
  zero_mem' := ⟨fun _ => U.zero_mem,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    exact ⟨fun x => U.add_mem (hf x) (hg x),
      fun m x => by simp only [LinearMap.add_apply,map_add,hf',hg']⟩
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    exact ⟨fun x => U.smul_mem c (hf x),
      fun m x => by simp only [LinearMap.smul_apply,map_smul,hf']⟩

theorem different (i j : ι) (hij : i ≠ j) (f : S i →ₗ[K] S i)
    (z : A.columns U j) (x : S j) : A.act i f (z.val x) = 0 := by
  have he : A.act j LinearMap.id (z.val x) = z.val x := z.property.2 _ x
  rw [← he,A.orth i j hij]

def image (j : ι) : Submodule K W :=
  Submodule.span K {y | ∃ z : A.columns U j, ∃ x, z.val x = y}

def column (h : A.Stable U) (j : ι) (l : Dual K (S j)) (u : U) :
    A.columns U j := by
  let f : S j →ₗ[K] W := (LinearMap.applyₗ u.val).comp
    ((A.act j).comp (LinearMap.smulRightₗ l))
  refine ⟨f,fun x => h j _ _ u.property,?_⟩
  intro m x
  change A.act j m (A.act j (l.smulRight x) u.val) = A.act j (l.smulRight (m x)) u.val
  have hm : m.comp (l.smulRight x) = l.smulRight (m x) := by
    apply LinearMap.ext
    intro t
    rw [LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]
  rw [A.times,hm]

variable [∀ i, FiniteDimensional K (S i)]

theorem block_mem (h : A.Stable U) (j : ι) (u : U) :
    A.act j LinearMap.id u.val ∈ A.image U j := by
  let b := finBasis K (S j)
  have he : ∑ i, (b.dualBasis i).smulRight (b i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Basis.dualBasis_apply,
      LinearMap.id_apply,b.sum_repr]
  rw [← he,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.subset_span ⟨A.column U h j (b.dualBasis i) u,b i,rfl⟩

theorem spans (h : A.Stable U) : U = ⨆ j, A.image U j := by
  apply le_antisymm
  · intro x hx
    let z : U := ⟨x,hx⟩
    have he : (∑ j, A.act j LinearMap.id x) = x := by
      rw [← LinearMap.sum_apply,A.unit,LinearMap.id_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro j _
    exact (le_iSup (A.image U) j : A.image U j ≤ _) (A.block_mem U h j z)
  · apply iSup_le
    intro j
    apply Submodule.span_le.mpr
    rintro v ⟨z,x,rfl⟩
    exact z.property.1 _

variable {V Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

/-- The space of intertwiners, as a linear subspace. -/
def hom (B : SplitAct K S V) : Submodule K (W →ₗ[K] V) where
  carrier := {f | ∀ j (m : S j →ₗ[K] S j) x, B.act j m (f x) = f (A.act j m x)}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro f g hf hg j m x
    simp only [LinearMap.add_apply,map_add,hf j m,hg j m]
  smul_mem' := by
    intro c f hf j m x
    simp only [LinearMap.smul_apply,map_smul,hf j m]

def compose {A : SplitAct K S W} {B : SplitAct K S V} {C : SplitAct K S Z}
    (g : B.hom C) (f : A.hom B) : A.hom C :=
  ⟨g.val.comp f.val,fun j m x => by
    simp only [LinearMap.comp_apply,g.property j m,f.property j m]⟩

section Tests
variable [FiniteDimensional K W]
variable {a₀ : A.hom A → WithTop ℝ}

/-- The test object G over the simple label j, with the full spaces of equivariant maps as
columns and rows. -/
structure Test (j : ι) (w : AddValuation K (WithTop ℝ))
    (γ : WithTop ℝ) (a₀ : A.hom A → WithTop ℝ) where
  G : Type
  [addG : AddCommGroup G]
  [mulG : Module K G]
  [finG : FiniteDimensional K G]
  B : SplitAct K S G
  q : G →ₗ[K] S j
  onto : Function.Surjective q
  intertwine : ∀ m z, q (B.act j m z) = m (q z)
  pairing : (A.hom B) ≃ₗ[K] Dual K (B.hom A)
  pair : ∀ (y : A.hom B) (x : B.hom A),
    pairing y x = LinearMap.trace K G (y.val.comp x.val)
  s : B.hom A → WithTop ℝ
  r : A.hom B → WithTop ℝ
  norm : IsNorm w s
  gap : PairingGap w s r pairing γ
  cost : ∀ x y, s x + r y ≤ a₀ (compose x y)

attribute [instance] Test.addG Test.mulG Test.finG

variable {j : ι}
omit [∀ i, FiniteDimensional K (S i)] [FiniteDimensional K W] in
theorem Test.zero (T : A.Test j w γ a₀) (i : ι) (h : j ≠ i)
    (f : S i →ₗ[K] S i) (z : T.G) : T.q (T.B.act i f z) = 0 := by
  have he := T.intertwine LinearMap.id (T.B.act i f z)
  rw [T.B.orth j i h,map_zero,LinearMap.id_apply] at he
  exact he.symm

def Test.input (T : A.Test j w γ a₀) : A.columns U j →ₗ[K] T.B.hom A where
  toFun x := ⟨x.val.comp T.q,by
    intro i m z
    simp only [LinearMap.comp_apply]
    by_cases hi : i = j
    · subst i
      rw [T.intertwine,x.property.2]
    · rw [A.different U i j hi,T.zero A i (Ne.symm hi),map_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    ext
    rfl
  map_smul' c x := by
    apply Subtype.ext
    ext
    rfl

variable [∀ i, Nontrivial (S i)]

def Test.channel (T : A.Test j w γ a₀) :
    Channel w γ a₀ (A.hom A).subtype where
  S := S j
  G := T.G
  U := A.columns U j
  V := T.B.hom A
  R := A.hom T.B
  q := T.q
  cover := T.onto
  col := (A.columns U j).subtype
  colInj := Submodule.subtype_injective _
  j := T.input A U
  eval := (T.B.hom A).subtype
  row := (A.hom T.B).subtype
  prod := compose
  realizes _ := rfl
  compose _ _ := rfl
  act := A.act j
  left _ x _ := x.property.2 _ _
  right f z y := by
    change T.q (z.val (A.act j f y)) = _
    rw [← z.property j f y,T.intertwine]
    rfl
  pairing := T.pairing
  pair := T.pair
  s := T.s
  r := T.r
  norm := T.norm
  gap := T.gap
  cost := T.cost

/-- Uniform equivariant projection onto every invariant subspace. -/
theorem projection (hU : A.Stable U) (T : ∀ j, A.Test j w γ a₀)
    (ha : IsNorm w a₀) (balls : ScalarBalls w) (full : Function.Surjective w) :
    ∃ e : A.hom A, 0 ≤ γ + a₀ e ∧ Targets (A.hom A).subtype U e :=
  bounded_projection (fun i => (T i).channel A U) ha balls full
    (fun i j h x z => A.different U i j h LinearMap.id x z) (A.spans U hU)

end Tests
end SplitAct
end LeanK6.Flag
