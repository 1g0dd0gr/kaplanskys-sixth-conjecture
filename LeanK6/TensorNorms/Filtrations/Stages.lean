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

public import LeanK6.TensorNorms.Filtrations.Tower

@[expose] public section

/-!
# Recovering an unused tensor factor after successive cuts

The full matrix algebra of the unused factor acts on vectors. This action induces
actions on stable subspaces and quotients. A tensor equivalence recovers the unused
factor together with its multiplicity space, without any norm bound on the matrix
units.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open Module
open scoped TensorProduct

structure Slot (K E V : Type) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] where
  op : End K E →ₗ[K] End K V
  one : op LinearMap.id = LinearMap.id
  mul : ∀ f g x, op f (op g x) = op (f.comp g) x

namespace Slot
variable {K E V W F : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup F] [Module K F] (A : Slot K E V)

def idSlot (K E : Type) [Field K] [AddCommGroup E] [Module K E] : Slot K E E :=
  ⟨LinearMap.id,rfl,fun _ _ _ => rfl⟩

def through (D : Slot K F E) : Slot K F V where
  op := A.op.comp D.op
  one := by rw [LinearMap.comp_apply,D.one,A.one]
  mul f g x := by
    have h : (D.op f).comp (D.op g) = D.op (f.comp g) := LinearMap.ext (D.mul f g)
    simp only [LinearMap.comp_apply,A.mul,h]

def addRight (W : Type) [AddCommGroup W] [Module K W] : Slot K E (V ⊗[K] W) where
  op := (LinearMap.rTensorHom W).comp A.op
  one := by rw [LinearMap.comp_apply,A.one]; exact LinearMap.rTensor_id W V
  mul f g x := by
    have h : (A.op f).comp (A.op g) = A.op (f.comp g) := LinearMap.ext (A.mul f g)
    change (A.op f).rTensor W ((A.op g).rTensor W x) = (A.op (f.comp g)).rTensor W x
    rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,h]

def addLeft (W : Type) [AddCommGroup W] [Module K W] : Slot K E (W ⊗[K] V) where
  op := (LinearMap.lTensorHom W).comp A.op
  one := by rw [LinearMap.comp_apply,A.one]; exact LinearMap.lTensor_id W V
  mul f g x := by
    have h : (A.op f).comp (A.op g) = A.op (f.comp g) := LinearMap.ext (A.mul f g)
    change (A.op f).lTensor W ((A.op g).lTensor W x) = (A.op (f.comp g)).lTensor W x
    rw [← LinearMap.comp_apply,← LinearMap.lTensor_comp,h]

def Stable (S : Submodule K V) : Prop := ∀ m x, x ∈ S → A.op m x ∈ S

variable {S : Submodule K V} (h : A.Stable S)
include h in
def sub : Slot K E S where
  op := {
    toFun := fun m => (A.op m).restrict (h m)
    map_add' := by
      intro f g
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A.op (f+g) x = A.op f x + A.op g x
      rw [map_add,LinearMap.add_apply]
    map_smul' := by
      intro a f
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A.op (a • f) x = a • A.op f x
      rw [map_smul,LinearMap.smul_apply] }
  one := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A.op LinearMap.id x = x
    rw [A.one,LinearMap.id_apply]
  mul f g x := Subtype.ext (A.mul f g x)

include h in
def quot : Slot K E (V ⧸ S) where
  op := {
    toFun := fun m => S.mapQ S (A.op m) (fun _ hx => h m _ hx)
    map_add' := by
      intro f g
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := S.mkQ_surjective x
      change S.mkQ (A.op (f+g) z) = S.mkQ (A.op f z) + S.mkQ (A.op g z)
      rw [map_add,LinearMap.add_apply,map_add]
    map_smul' := by
      intro a f
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := S.mkQ_surjective x
      change S.mkQ (A.op (a • f) z) = a • S.mkQ (A.op f z)
      rw [map_smul,LinearMap.smul_apply,map_smul] }
  one := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    change S.mkQ (A.op LinearMap.id z) = S.mkQ z
    rw [A.one,LinearMap.id_apply]
  mul f g x := by
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    exact congrArg S.mkQ (A.mul f g z)

def columns : Submodule K (E →ₗ[K] V) where
  carrier := {z | ∀ m x, A.op m (z x) = z (m x)}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro f g hf hg m x
    simp only [LinearMap.add_apply,map_add,hf m,hg m]
  smul_mem' := by
    intro c f hf m x
    simp only [LinearMap.smul_apply,map_smul,hf m]

def select (l : Dual K E) : V →ₗ[K] A.columns :=
  (((A.op.comp (LinearMap.smulRightₗ l)).flip)).codRestrict A.columns (by
    intro z m x
    change A.op m (A.op (l.smulRight x) z) = A.op (l.smulRight (m x)) z
    have hm : m.comp (l.smulRight x) = l.smulRight (m x) := by
      apply LinearMap.ext
      intro t
      rw [LinearMap.comp_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smulRight_apply]
    rw [A.mul,hm])

theorem select_column (l : Dual K E) (x : E) (z : A.columns) :
    A.select l (z.val x) = l x • z := by
  apply Subtype.ext
  apply LinearMap.ext
  intro t
  change A.op (l.smulRight t) (z.val x) = l x • z.val t
  rw [z.property,LinearMap.smulRight_apply,map_smul]

def assemble : E ⊗[K] A.columns →ₗ[K] V := TensorProduct.lift A.columns.subtype.flip

variable [FiniteDimensional K E]
def recover : V →ₗ[K] E ⊗[K] A.columns :=
  let b := finBasis K E
  ∑ i, (TensorProduct.mk K _ _ (b i)).comp (A.select (b.dualBasis i))

theorem assemble_recover (v : V) : A.assemble (A.recover v) = v := by
  let b := finBasis K E
  have he : ∑ i, (b.dualBasis i).smulRight (b i) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,Basis.dualBasis_apply,
      LinearMap.id_apply,b.sum_repr]
  simp only [recover,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,TensorProduct.mk_apply]
  change ∑ i, A.op ((b.dualBasis i).smulRight (b i)) v = v
  rw [← LinearMap.sum_apply,← map_sum,he,A.one,LinearMap.id_apply]

theorem recover_assemble (z : E ⊗[K] A.columns) : A.recover (A.assemble z) = z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,h,k]
  | tmul e v =>
    change A.recover (v.val e) = _
    simp only [recover,LinearMap.sum_apply,LinearMap.comp_apply,A.select_column,
      TensorProduct.mk_apply, TensorProduct.tmul_smul,
      Basis.dualBasis_apply]
    simp only [TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul,Basis.sum_repr]

def factor : E ⊗[K] A.columns ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap A.assemble A.recover
    (LinearMap.ext A.assemble_recover) (LinearMap.ext A.recover_assemble)

theorem factor_natural (m : End K E) (z : E ⊗[K] A.columns) :
    A.op m (A.factor z) = A.factor (m.rTensor _ z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  | tmul e v =>
    rw [LinearMap.rTensor_tmul]
    exact v.property m e

end Slot
end LeanK6.Flag.TensorSlots

end

/-!
# Successive refinements with two unused tensor factors

A chart carries the two norms defining the reference product and a separate ambient
norm. Restriction and quotient use a pair of linear maps on the corresponding side of
the cut. The operator comparison applies to sums of elementary matrices on the two
tails, including maps across the cut.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K : Type} [Field K]
structure Stage (w : AddValuation K (WithTop ℝ)) (E F : Type)
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] where
  V : Type
  W : Type
  [gV : AddCommGroup V]
  [mV : Module K V]
  [fV : FiniteDimensional K V]
  [gW : AddCommGroup W]
  [mW : Module K W]
  [fW : FiniteDimensional K W]
  s : V → WithTop ℝ
  r : W → WithTop ℝ
  a : V ⊗[K] W → WithTop ℝ
  hs : IsNorm w s
  hr : IsNorm w r
  ha : IsNorm w a
  A : Slot K E V
  B : Slot K F W

attribute [instance] Stage.gV Stage.mV Stage.fV Stage.gW Stage.mW Stage.fW

variable {w : AddValuation K (WithTop ℝ)} {E F D G : Type}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup G] [Module K G]
namespace Stage

variable {S T U : Stage w E F}

def packet (S : Stage w E F) (balls : ScalarBalls w) (full : Function.Surjective w) :
    Packet w := space balls full S.hs S.hr S.ha

def shrink (S : Stage w E F) (L : Slot K D E) (R : Slot K G F) : Stage w D G :=
  ⟨S.V,S.W,S.s,S.r,S.a,S.hs,S.hr,S.ha,S.A.through L,S.B.through R⟩

structure Arrow (S T : Stage w E F) where
  l : S.V →ₗ[K] T.V
  r : S.W →ₗ[K] T.W
  left : ∀ f x, T.A.op f (l x) = l (S.A.op f x)
  right : ∀ g y, T.B.op g (r y) = r (S.B.op g y)

def Arrow.op (j : Arrow S T) : S.V ⊗[K] S.W →ₗ[K] T.V ⊗[K] T.W := TensorProduct.map j.l j.r

def Arrow.shrink (j : Arrow S T) (L : Slot K D E) (R : Slot K G F) :
    Arrow (S.shrink L R) (T.shrink L R) :=
  ⟨j.l,j.r,fun f => j.left (L.op f),fun g => j.right (R.op g)⟩

inductive Path : Stage w E F → Stage w E F → Prop
  | here (S : Stage w E F) : Path S S
  | pull {S T U : Stage w E F} (prev : Path S T) (j : Arrow U T)
      (inj : Function.Injective j.op)
      (l : T.s ∘ j.l = U.s) (r : T.r ∘ j.r = U.r) (a : T.a ∘ j.op = U.a) : Path S U
  | push {S T U : Stage w E F} (prev : Path S T) (j : Arrow T U)
      (l : IsQuotient j.l T.s U.s) (r : IsQuotient j.r T.r U.r)
      (a : IsQuotient j.op T.a U.a) : Path S U

theorem Path.trans (h : Path S T) (g : Path T U) : Path S U := by
  induction g with
  | here => exact h
  | pull _ j inj l r a ih => exact .pull ih j inj l r a
  | push _ j l r a ih => exact .push ih j l r a

theorem Path.shrink (h : Path S T) (L : Slot K D E) (R : Slot K G F) :
    Path (S.shrink L R) (T.shrink L R) := by
  induction h with
  | here => exact .here _
  | pull _ j inj l r a ih => exact .pull ih (j.shrink L R) inj l r a
  | push _ j l r a ih => exact .push ih (j.shrink L R) l r a

variable {I : Type*} [Fintype I] (f : I → End K E) (g : I → End K F)

def operator (S : Stage w E F) : End K (S.V ⊗[K] S.W) :=
  ∑ i, TensorProduct.map (S.A.op (f i)) (S.B.op (g i))

theorem Arrow.natural (j : Arrow S T) (x : S.V ⊗[K] S.W) :
    operator f g T (j.op x) = j.op (operator f g S x) := by
  simp only [operator,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hl : (T.A.op (f i)).comp j.l = j.l.comp (S.A.op (f i)) := LinearMap.ext (j.left _)
  have hr : (T.B.op (g i)).comp j.r = j.r.comp (S.B.op (g i)) := LinearMap.ext (j.right _)
  rw [op,TensorProduct.map_map,TensorProduct.map_map,hl,hr]

theorem Path.history (h : Path S T) :
    History S.a (operator f g S) T.a (operator f g T) := by
  induction h with
  | here => exact .start
  | pull _ j inj _ _ a ih =>
    rw [← a]
    exact .pull ih j.op inj (j.natural f g)
  | push _ j _ _ a ih =>
    exact .push ih j.op a (fun x => (j.natural f g x).symm)

theorem Path.ambient (h : Path S T) {c : ℝ}
    (h₀ : Gain c S.a S.a (operator f g S)) :
    Gain c T.a T.a (operator f g T) := by
  induction h with
  | here => exact h₀
  | pull _ j _ _ _ a ih =>
    rw [← a]
    exact ih.restrict j.op j.op (fun x => (j.natural f g x).symm)
  | push _ j _ _ a ih =>
    exact ih.quotient a a (fun x => (j.natural f g x).symm)

theorem Path.right (h : Path S T) (y : End K F) {c : ℝ}
    (h₀ : Gain c S.r S.r (S.B.op y)) : Gain c T.r T.r (T.B.op y) := by
  induction h with
  | here => exact h₀
  | pull _ j _ _ r _ ih =>
    rw [← r]
    exact ih.restrict j.r j.r (fun x => (j.right y x).symm)
  | push _ j _ r _ ih =>
    exact ih.quotient r r (fun x => (j.right y x).symm)

/-- Admissibility of an *ambient* Ξ projector on both spaces suffices,
even after several restrictions and quotients on either side. -/
theorem Path.detector (h : Path S T) (y : End K F)
    (h₀ : Gain 0 S.r S.r (S.B.op y))
    (h₁ : Gain 0 S.a S.a (TensorProduct.map LinearMap.id (S.B.op y))) :
    (∀ x, T.r x ≤ T.r (T.B.op y x)) ∧
      (∀ x, T.a x ≤ T.a (TensorProduct.map LinearMap.id (T.B.op y) x)) := by
  refine ⟨(h.right y h₀).at_zero,?_⟩
  have op (V : Stage w E F) :
      operator (fun _ : Unit => LinearMap.id) (fun _ => y) V =
        TensorProduct.map LinearMap.id (V.B.op y) := by simp [operator,V.A.one]
  rw [← op S] at h₁
  rw [← op T]
  exact (h.ambient _ _ h₁).at_zero

/-- Once a bare slot has been cut off, its displayed multiplicity
can be read off over either side, irrespective of the chosen branch. -/
def display (S : Stage w E F) [FiniteDimensional K E] [FiniteDimensional K F] :
    (E ⊗[K] S.A.columns) ⊗[K] (F ⊗[K] S.B.columns) ≃ₗ[K] S.V ⊗[K] S.W :=
  TensorProduct.congr S.A.factor S.B.factor

theorem idQuot {U : Type} [AddCommGroup U] [Module K U] (s : U → WithTop ℝ) :
    IsQuotient (LinearMap.id (R := K)) s s := by
  intro y
  refine ⟨?_,⟨y,rfl,rfl⟩⟩
  rintro x rfl
  exact le_rfl

def restrictL (S : Stage w E F) (P : Submodule K S.V)
    (hp : S.A.Stable P) (balls : ScalarBalls w) (full : Function.Surjective w) : Stage w E F :=
  ⟨P,S.W,S.s ∘ P.subtype,S.r,S.a ∘ subL P S.W,S.hs.restrict P,S.hr,
    TensorCut.restrictL P balls full S.hs S.ha,S.A.sub hp,S.B⟩

theorem takeL (S : Stage w E F) (P : Submodule K S.V)
    (hp : S.A.Stable P) (balls : ScalarBalls w) (full : Function.Surjective w) :
    Path S (S.restrictL P hp balls full) := by
  let j : Arrow (S.restrictL P hp balls full) S :=
    ⟨P.subtype,LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩
  exact .pull (.here S) j (injectiveL P balls full S.hs) rfl rfl rfl

def restrictR (S : Stage w E F) (Q : Submodule K S.W)
    (hq : S.B.Stable Q) (balls : ScalarBalls w) (full : Function.Surjective w) : Stage w E F :=
  ⟨S.V,Q,S.s,S.r ∘ Q.subtype,S.a ∘ subR Q S.V,S.hs,S.hr.restrict Q,
    TensorCut.restrictR Q balls full S.hr S.ha,S.A,S.B.sub hq⟩

theorem takeR (S : Stage w E F) (Q : Submodule K S.W)
    (hq : S.B.Stable Q) (balls : ScalarBalls w) (full : Function.Surjective w) :
    Path S (S.restrictR Q hq balls full) := by
  let j : Arrow (S.restrictR Q hq balls full) S :=
    ⟨LinearMap.id,Q.subtype,fun _ _ => rfl,fun _ _ => rfl⟩
  exact .pull (.here S) j (injectiveR Q balls full S.hr) rfl rfl rfl

def outLeft (S : Stage w E F) (P : Submodule K S.V) (hp : S.A.Stable P)
    {s' : S.V ⧸ P → WithTop ℝ} {a' : (S.V ⧸ P) ⊗[K] S.W → WithTop ℝ}
    (hs' : IsNorm w s') (ha' : IsNorm w a') : Stage w E F :=
  ⟨S.V ⧸ P,S.W,s',S.r,a',hs',S.hr,ha',S.A.quot hp,S.B⟩

theorem outL_path (S : Stage w E F) (P : Submodule K S.V) (hp : S.A.Stable P)
    {s' : S.V ⧸ P → WithTop ℝ} {a' : (S.V ⧸ P) ⊗[K] S.W → WithTop ℝ}
    (hs' : IsNorm w s') (ha' : IsNorm w a') (hq : IsQuotient P.mkQ S.s s')
    (h : IsQuotient (outL P S.W) S.a a') :
    Path S (S.outLeft P hp hs' ha') := by
  let j : Arrow S (S.outLeft P hp hs' ha') := ⟨P.mkQ,LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩
  exact .push (.here _) j hq (idQuot _) h
def outRight (S : Stage w E F) (Q : Submodule K S.W) (hq : S.B.Stable Q)
    {r' : S.W ⧸ Q → WithTop ℝ} {a' : S.V ⊗[K] (S.W ⧸ Q) → WithTop ℝ}
    (hr' : IsNorm w r') (ha' : IsNorm w a') : Stage w E F :=
  ⟨S.V,S.W ⧸ Q,S.s,r',a',S.hs,hr',ha',S.A,S.B.quot hq⟩

theorem outR_path (S : Stage w E F) (Q : Submodule K S.W) (hQ : S.B.Stable Q)
    {r' : S.W ⧸ Q → WithTop ℝ} {a' : S.V ⊗[K] (S.W ⧸ Q) → WithTop ℝ}
    (hr' : IsNorm w r') (ha' : IsNorm w a') (hq : IsQuotient Q.mkQ S.r r')
    (h : IsQuotient (outR Q S.V) S.a a') :
    Path S (S.outRight Q hQ hr' ha') := by
  let j : Arrow S (S.outRight Q hQ hr' ha') := ⟨LinearMap.id,Q.mkQ,fun _ _ => rfl,fun _ _ => rfl⟩
  exact .push (.here _) j (idQuot _) hq h

end Stage
end LeanK6.Flag.TensorSlots

end
