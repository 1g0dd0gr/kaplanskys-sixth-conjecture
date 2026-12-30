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

public import LeanK6.TensorNorms.Filtrations.Rotation

@[expose] public section

/-!
# Exposing the next letter in an arbitrary descendant

The data for a letter live on the original, undecomposed tails.
They include one matrix embedding and one detector for each Ξ cell,
independent of the preceding subquotients. The multiplicities, maps
and norms in a descendant are constructed by factoring its two slots.
All maps are reindexed separately on the two sides of the bar.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    {w : AddValuation K (WithTop ℝ)}
    {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    {n : ℕ} {q : Matrix B P K} {ρ : ℝ}

section Full
variable {K T X U V : Type} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

theorem tensor_inj {f : T →ₗ[K] X} {g : U →ₗ[K] V} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (TensorProduct.map f g) := by
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨s,hs⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact Function.LeftInverse.injective (g := TensorProduct.map p s)
    (tensor_inverse f g p s (fun x => LinearMap.congr_fun hp x) (fun x => LinearMap.congr_fun hs x))

theorem comap_right (f : T →ₗ[K] X) (g : U →ₗ[K] V) (hg : Function.Injective g) :
    (LinearMap.range (f.rTensor V)).comap (g.lTensor X) = LinearMap.range (f.rTensor U) := by
  obtain ⟨s,hs⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨s.lTensor T y,?_⟩
    change TensorProduct.map f LinearMap.id y = TensorProduct.map LinearMap.id g x at hy
    have h := congrArg (TensorProduct.map (LinearMap.id (M := X)) s) hy
    change TensorProduct.map f LinearMap.id (TensorProduct.map LinearMap.id s y) = x
    simpa only [TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id,
      hs,TensorProduct.map_id,LinearMap.id_apply] using h
  · rintro ⟨y,rfl⟩
    refine ⟨g.lTensor T y,?_⟩
    change TensorProduct.map f LinearMap.id (TensorProduct.map LinearMap.id g y) =
      TensorProduct.map LinearMap.id g (TensorProduct.map f LinearMap.id y)
    simp only [TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]

end Full

/-- The slots already present in the original word. The ambient order
on each side is arbitrary, to allow a change by a half-braiding. -/
structure Letter (q : Matrix B P K) (n : ℕ) (ρ : ℝ) (E F D J : Type)
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J] where
  A : Slot K D E
  B' : Slot K J F
  front : D ⊗[K] (P → K) ≃ₗ[K] E
  front_action : Slot K D (D ⊗[K] (P → K))
  front_op : ∀ m x, A.op m (front x) = front (front_action.op m x)
  descend : front_action.Descends (Coev.left q.mulVecLin D)
  U : ℕ → Type
  [gU : ∀ i, AddCommGroup (U i)]
  [mU : ∀ i, Module K (U i)]
  [fU : ∀ i, FiniteDimensional K (U i)]
  C : ∀ i, Slot K J ((P → K) ⊗[K] U i)
  preserve : ∀ i < n, (C i).Preserves
    (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin (U i))
  step : ∀ i, U (i+1) ≃ₗ[K] U i ⊗[K] Fiber q K K
  size : (Fintype.card P : ℝ) * finrank K F ≤ (finrank K (U 0) : ℝ) * ρ
  enter : ∀ i, (P → K) ⊗[K] U i →ₗ[K] F
  inj : ∀ i < n, Function.Injective (enter i)
  natural : ∀ i < n, ∀ m x, B'.op m (enter i x) = enter i ((C i).op m x)
  detect : Fin n → End K F
  wholeSpace : ℕ → Type
  [gY : ∀ i, AddCommGroup (wholeSpace i)]
  [mY : ∀ i, Module K (wholeSpace i)]
  [fY : ∀ i, FiniteDimensional K (wholeSpace i)]
  slot : ∀ i, Slot K J ((P → K) ⊗[K] wholeSpace i)
  vertical : ∀ i < n, (slot i).Preserves
    (Coev.right (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin (wholeSpace i))
  body : ∀ i, (P → K) ⊗[K] wholeSpace i →ₗ[K] F
  bodyInj : ∀ i < n, Function.Injective (body i)
  bodyNat : ∀ i < n, ∀ m x, B'.op m (body i x) = body i ((slot i).op m x)
  fix : ∀ i : Fin n, ∀ x, detect i (body i.val x) = body i.val x
  orth : ∀ i k : Fin n, k ≠ i → ∀ x, detect i (body k.val x) = 0
  dimension : (∑ i : Fin n, finrank K ((P → K) ⊗[K] wholeSpace i.val)) = finrank K F
  inc : ∀ i, U i →ₗ[K] wholeSpace i
  mono : ∀ i, Function.Injective (inc i)
  factor : ∀ i < n, ∀ x, body i ((inc i).lTensor (P → K) x) = enter i x

attribute [instance] Letter.gU Letter.mU Letter.fU Letter.gY Letter.mY Letter.fY
namespace Letter
variable (t : Letter q n ρ E F D J)
variable [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K D]
variable (S : Stage w E F)
abbrev L (D : Type) [AddCommGroup D] [Module K D] := D ⊗[K] S.A.columns
abbrev W := F ⊗[K] S.B.columns
abbrev R (i : ℕ) := t.U i ⊗[K] S.B.columns

def left : (L S D ⊗[K] (P → K)) ≃ₗ[K] S.V :=
  (TensorProduct.rightComm K D S.A.columns (P → K)).trans
    ((TensorProduct.congr t.front (LinearEquiv.refl K S.A.columns)).trans S.A.factor)

def leftSlot : Slot K D (L S D ⊗[K] (P → K)) :=
  t.front_action.moveLeft S.A.columns

def rightSlot : Slot K J (W S) := t.B'.addRight S.B.columns

def family (i : ℕ) : Slot K J ((P → K) ⊗[K] t.R S i) :=
  (t.C i).moveRight S.B.columns

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem left_stable : (t.leftSlot S).Stable (Coev.k q.mulVecLin (L S D)) :=
  Slot.leftStable t.descend _

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem right_stable (i : ℕ) (hi : i < n) : (t.family S i).Stable (Factors.S q (t.R S i)) :=
  Slot.rightStable (i := ((Coev.dualModel K P).toLinearMap.comp q.mulVecLin.dualMap).comp
    (Coev.dualModel K B).symm.toLinearMap) (t.preserve i hi) _

omit [FiniteDimensional K D] [FiniteDimensional K F] in
theorem left_natural (m : End K D) (x : L S D ⊗[K] (P → K)) :
    S.A.op (t.A.op m) (t.left S x) = t.left S ((t.leftSlot S).op m x) := by
  simp only [left,LinearEquiv.trans_apply,S.A.factor_natural,leftSlot,Slot.moveLeft,
    Slot.rotate_apply]
  have eq : (t.A.op m).comp t.front.toLinearMap = t.front.toLinearMap.comp
      (t.front_action.op m) := LinearMap.ext (t.front_op m)
  change S.A.factor ((t.A.op m).rTensor _ (t.front.toLinearMap.rTensor _
    (TensorProduct.rightComm K D S.A.columns (P → K) x))) =
    S.A.factor (t.front.toLinearMap.rTensor _ ((t.front_action.op m).rTensor _
      (TensorProduct.rightComm K D S.A.columns (P → K) x)))
  rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,eq,LinearMap.rTensor_comp,
    LinearMap.comp_apply]

def stage : Stage w D J :=
  (S.shrink t.A t.B').reframe (t.leftSlot S) (t.rightSlot S)
    (t.left S) S.B.factor

theorem path : Stage.Path (S.shrink t.A t.B') (t.stage S) :=
  Stage.reframe_path _ _ _ _ _ (t.left_natural S) (fun m => S.B.factor_natural (t.B'.op m))

def shift (i : ℕ) : t.R S (i+1) ≃ₗ[K] (t.R S i) ⊗[K] Fiber q K K :=
  (TensorProduct.congr (t.step i) (LinearEquiv.refl K S.B.columns)).trans
    (TensorProduct.rightComm K _ _ _)

def j (i : ℕ) : (P → K) ⊗[K] t.R S i →ₗ[K] W S :=
  ((t.enter i).rTensor S.B.columns).comp
    (TensorProduct.assoc K (P → K) (t.U i) S.B.columns).symm.toLinearMap

def e (i : Fin n) : End K (W S) := (t.detect i).rTensor S.B.columns

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem j_inj (i : ℕ) (hi : i < n) : Function.Injective (t.j S i) := by
  obtain ⟨f,hf⟩ := (t.enter i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (t.inj i hi))
  have inj : Function.Injective ((t.enter i).rTensor S.B.columns) :=
    Function.LeftInverse.injective (g := f.rTensor S.B.columns)
      (tensor_inverse _ LinearMap.id _ LinearMap.id (fun x => LinearMap.congr_fun hf x) (fun _ => rfl))
  exact inj.comp (TensorProduct.assoc K _ _ _).symm.injective

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem j_natural (i : ℕ) (hi : i < n) (m : End K J) (x : (P → K) ⊗[K] t.R S i) :
    (t.rightSlot S).op m (t.j S i x) =
      t.j S i ((t.family S i).op m x) := by
  have eq : (t.B'.op m).comp (t.enter i) = (t.enter i).comp ((t.C i).op m) :=
    LinearMap.ext (t.natural i hi m)
  change (t.B'.op m).rTensor _ (t.j S i x) = _
  simp only [j,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,family,Slot.moveRight]
  rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,eq,LinearMap.rTensor_comp,
    LinearMap.comp_apply]
  exact congrArg ((t.enter i).rTensor S.B.columns)
    (((t.C i).addRight S.B.columns).rotate_apply
      (TensorProduct.assoc K (P → K) (t.U i) S.B.columns).symm m x).symm

def slotMap (i : ℕ) : (P → K) ⊗[K] (t.wholeSpace i ⊗[K] S.B.columns) →ₗ[K] W S :=
  ((t.body i).rTensor S.B.columns).comp
    (TensorProduct.assoc K (P → K) (t.wholeSpace i) S.B.columns).symm.toLinearMap

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem slotMap_inj (i : ℕ) (hi : i < n) : Function.Injective (t.slotMap S i) := by
  obtain ⟨f,hf⟩ := (t.body i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (t.bodyInj i hi))
  have inj : Function.Injective ((t.body i).rTensor S.B.columns) :=
    Function.LeftInverse.injective (g := f.rTensor S.B.columns)
      (tensor_inverse _ LinearMap.id _ LinearMap.id (fun x => LinearMap.congr_fun hf x) (fun _ => rfl))
  exact inj.comp (TensorProduct.assoc K _ _ _).symm.injective

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem slotMap_nat (i : ℕ) (hi : i < n) (m : End K J) (x : (P → K) ⊗[K] (t.wholeSpace i ⊗[K] S.B.columns)) :
    (t.rightSlot S).op m (t.slotMap S i x) =
      t.slotMap S i (((t.slot i).moveRight S.B.columns).op m x) := by
  have eq : (t.B'.op m).comp (t.body i) = (t.body i).comp ((t.slot i).op m) :=
    LinearMap.ext (t.bodyNat i hi m)
  change (t.B'.op m).rTensor _ (t.slotMap S i x) = _
  simp only [slotMap,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Slot.moveRight]
  rw [← LinearMap.comp_apply,← LinearMap.rTensor_comp,eq,LinearMap.rTensor_comp,
    LinearMap.comp_apply]
  exact congrArg ((t.body i).rTensor S.B.columns)
    (((t.slot i).addRight S.B.columns).rotate_apply
      (TensorProduct.assoc K (P → K) (t.wholeSpace i) S.B.columns).symm m x).symm

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem fixed (i : Fin n) (x : (P → K) ⊗[K] (t.wholeSpace i.val ⊗[K] S.B.columns)) :
    t.e S i (t.slotMap S i.val x) = t.slotMap S i.val x := by
  have h : (t.detect i).comp (t.body i.val) = t.body i.val := LinearMap.ext (t.fix i)
  simp only [e,slotMap,LinearMap.comp_apply,← LinearMap.rTensor_comp_apply,h]

omit [FiniteDimensional K D] [FiniteDimensional K F] [FiniteDimensional K E] in
theorem separate (i k : Fin n) (hi : k ≠ i) (x : (P → K) ⊗[K] (t.wholeSpace k.val ⊗[K] S.B.columns)) :
    t.e S i (t.slotMap S k.val x) = 0 := by
  have h : (t.detect i).comp (t.body k.val) = 0 := LinearMap.ext (t.orth i k hi)
  simp only [e,slotMap,LinearMap.comp_apply,← LinearMap.rTensor_comp_apply,h,LinearMap.rTensor_zero,
    LinearMap.zero_apply]

def rows : Xi.Rows (t.rightSlot S) (fun i : Fin n => t.j S i.val)
    (fun i => Factors.S q (t.R S i.val)) (t.e S) where
  V i := (P → K) ⊗[K] (t.wholeSpace i.val ⊗[K] S.B.columns)
  D i := (t.slot i.val).moveRight S.B.columns
  enter i := t.slotMap S i.val
  inj i := t.slotMap_inj S i.val i.isLt
  natural i := t.slotMap_nat S i.val i.isLt
  fixed := t.fixed S
  orth := t.separate S
  dimension := by
    have h := congrArg (fun r => r * finrank K S.B.columns) t.dimension
    simp only [Finset.sum_mul,finrank_tensorProduct,mul_assoc] at h ⊢
    exact h
  inc i := ((t.inc i.val).rTensor S.B.columns).lTensor (P → K)
  factor i z := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y =>
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [TensorProduct.tmul_add,map_add,map_add,map_add,ha,hb]
      | tmul a b =>
        simp only [slotMap,j,LinearMap.comp_apply,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,
          LinearEquiv.coe_toLinearMap,TensorProduct.assoc_symm_tmul]
        have eq := t.factor i.val i.isLt (x ⊗ₜ[K] a)
        rw [LinearMap.lTensor_tmul] at eq
        rw [eq]
  vertical i := Factors.S q (t.wholeSpace i.val ⊗[K] S.B.columns)
  stable i := Slot.rightStable
    (i := ((Coev.dualModel K P).toLinearMap.comp q.mulVecLin.dualMap).comp
      (Coev.dualModel K B).symm.toLinearMap) (t.vertical i.val i.isLt) _
  induced i := comap_right
    (((Coev.dualModel K P).toLinearMap.comp q.mulVecLin.dualMap).comp
      (Coev.dualModel K B).symm.toLinearMap)
    ((t.inc i.val).rTensor S.B.columns)
    (tensor_inj (t.mono i.val) Function.injective_id)

theorem ratio (balls : ScalarBalls w) (full : Function.Surjective w) :
    ((t.stage S).packet balls full).rank ≤ (finrank K (L S D ⊗[K] t.R S 0) : ℝ) * ρ := by
  change (finrank K ((L S D ⊗[K] (P → K)) ⊗[K] W S) : ℝ) ≤ _
  have h := mul_le_mul_of_nonneg_left t.size
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank K (L S D)))
      (Nat.cast_nonneg (α := ℝ) (finrank K S.B.columns)))
  simp only [W,R,L,finrank_tensorProduct,finrank_pi,Nat.cast_mul] at h ⊢
  convert h using 1 <;> ring

end Letter
end LeanK6.Flag.TensorSlots

end

/-!
# Canonical linear subquotients in a finite sequence

Fix the untouched word at the root and a list of its letters. For each
letter, the two detector bounds are imposed on the original word.
The children are canonical subquotients. On reachable exteriors the
three normed diagrams describe insertion, top projection, and contraction.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut LeanK6.PartialTrace Module
open scoped TensorProduct
attribute [local instance] tpFinite
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    {w : AddValuation K (WithTop ℝ)}
    {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    {n m : ℕ} {q : Matrix B P K} {ρ c : ℝ} {X : Type*} {G : Aux K X P}

namespace Letter
variable (t : Letter q n ρ E F D J)
variable [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K D]
variable (S T : Stage w E F)

attribute [local implicit_reducible] stage Stage.shrink Stage.reframe sides
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 140000

def Integral : Prop := ∀ i, Gain 0 S.r S.r (S.B.op (t.detect i)) ∧
    Gain 0 S.a S.a (TensorProduct.map LinearMap.id (S.B.op (t.detect i)))

theorem detectors (h : t.Integral S) (path : S.Path T) (i : Fin n) :
    (∀ x, (t.stage T).a x ≤ (t.stage T).a (TensorProduct.map LinearMap.id (t.e T i) x)) ∧
    (∀ x, (t.stage T).r x ≤ (t.stage T).r (t.e T i x)) := by
  obtain ⟨hr,ha⟩ := path.detector _ (h i).1 (h i).2
  let f := (t.left T).toLinearMap
  let g := T.B.factor.toLinearMap
  have e : (T.B.op (t.detect i)).comp g = g.comp (t.e T i) :=
    LinearMap.ext (T.B.factor_natural _)
  constructor
  · intro x
    change T.a (TensorProduct.map f g x) ≤
      T.a (TensorProduct.map f g (TensorProduct.map LinearMap.id (t.e T i) x))
    have a := ha (TensorProduct.map f g x)
    rw [TensorProduct.map_map,LinearMap.id_comp,e] at a
    rwa [TensorProduct.map_map,LinearMap.comp_id]
  · intro x
    exact (hr _).trans_eq (congrArg T.r (T.B.factor_natural _ x))

abbrev Y := L T D ⊗[K] t.R T 0
def restricted (i : ℕ) : Total K (L T D) (t.R T i) P → WithTop ℝ :=
  (t.stage T).a ∘ TensorProduct.map LinearMap.id (t.j T i)

/-- The data for a fixed exterior are pointwise maps on the canonical
charts of the descendant. -/
structure Operations (G : Aux K X P) (c : ℝ)
    (t : Letter q n ρ E F D J) (T : Stage w E F) where
  a₀ : t.Y T → WithTop ℝ
  norm : IsNorm w a₀
  insert : ∀ i < n, Gain 0 (Tower.level (t.shift T) a₀ (t.restricted T) i)
    (t.restricted T i) (ins K P (L T D) (t.R T i))
  top : t.Y T → WithTop ℝ
  terminal : IsQuotient (Tower.π (t.shift T) (L T D) n)
    (Tower.level (t.shift T) a₀ (t.restricted T) n) top
  up : ℕ → t.Y T → WithTop ℝ
  U : Type
  V : Type
  [uG : AddCommGroup U]
  [uM : Module K U]
  [vG : AddCommGroup V]
  [vM : Module K V]
  δ : U ⊗[K] V → WithTop ℝ
  part : Submodule K V
  project : TopProjection w c δ part top (up 0)
  contract : ∀ i : Fin n, Contraction G q w (up i.val) (up (i.val+1))
  finish : up n = a₀

attribute [instance] Operations.uG Operations.uM Operations.vG Operations.vM

variable [Nonempty B] (balls : ScalarBalls w) (full : Function.Surjective w)

set_option maxHeartbeats 900000 in
theorem run {g : Matrix P B K} (hg : q * g = 1) (ints : t.Integral S)
    (hist : S.Path T) (ops : Operations G c t T)
    (tail : ∀ U : Stage w D J, (S.shrink t.A t.B').Path U →
      0 < (U.packet balls full).rank → Walk G q w n c ρ m (U.packet balls full)) :
    Walk G q w n c ρ (m+1) (T.packet balls full) := by
  let D₀ := t.stage T
  have h := t.detectors S T ints hist
  obtain ⟨M,_,_,_,branches⟩ := Tower.build_paths (K := K) (L := L T D) (q := q) (n := n) (D := D) (F := J) (G := G)
    (P := P) (R := t.R T) (W := F ⊗[K] T.B.columns) (t.shift T) ops.a₀ balls full hg
    D₀.hs D₀.hr D₀.ha (t.ratio T balls full) ops.norm (t.j T) (t.j_inj T)
    (t.e T) (fun i => (h i).1) (fun i => (h i).2)
    ops.insert ops.terminal ops.up ops.project ops.contract ops.finish
    (t.leftSlot T) (t.rightSlot T) (t.family T) (t.left_stable T) (t.j_natural T) (t.rows T)
  have d : Same (D₀.packet balls full) (T.packet balls full) :=
    Stage.reframe_same _ _ _ _ _ balls full
  apply d.walk
  apply Walk.next M
  intro Z hz pos
  obtain ⟨U,hU,rfl⟩ := branches _ hz pos
  exact tail U (((hist.shrink t.A t.B').trans (t.path T)).trans hU) pos

end Letter

def Stage.Live (S : Stage w E F) : Prop := 0 < (finrank K (S.V ⊗[K] S.W) : ℝ)

/-- A fixed list specifies the operations on the uncut word. Its last input shortens the
unprocessed suffix. -/
inductive Program (G : Aux K X P) (q : Matrix B P K) (n : ℕ) (c ρ : ℝ) :
    ℕ → {E F : Type} → [AddCommGroup E] → [Module K E] → [AddCommGroup F] →
      [Module K F] → Stage w E F → Prop
  | stop {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
      (S : Stage w E F) : Program G q n c ρ 0 S
  | next {m : ℕ} {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
      [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
      [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K D]
      {S : Stage w E F} (t : Letter q n ρ E F D J)
      (detectors : t.Integral S)
      (ops : ∀ T : Stage w E F, S.Path T → T.Live → Nonempty (Letter.Operations G c t T))
      (tail : Program G q n c ρ m (S.shrink t.A t.B')) : Program G q n c ρ (m+1) S

variable [Nonempty B] (balls : ScalarBalls w) (full : Function.Surjective w)

theorem Program.walk {g : Matrix P B K} (hg : q * g = 1)
    {S : Stage w E F} (p : Program G q n c ρ m S) (T : Stage w E F)
    (path : S.Path T) (pos : T.Live) :
    Walk G q w n c ρ m (T.packet balls full) := by
  induction p with
  | stop => exact .endPath _
  | next t detectors ops _ ih =>
    obtain ⟨u⟩ := ops _ path pos
    exact t.run _ _ balls full hg detectors path u (fun U h hp => ih U h hp)

end LeanK6.Flag.TensorSlots

end

/-!
# The powers T^j ⊂ X^j and Ξ in §6.2

Identify the coevaluation pullback with a subspace of X = P ⊗ P*. Each new copy of T
is inserted on the left. The coordinates of `Tower.shift` implement the reordering.
The projectors are the projections of Ξ onto its X^j summands.
-/
noncomputable section
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K T X U V : Type} [Field K] [AddCommGroup T] [Module K T]
    [AddCommGroup X] [Module K X] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V]

structure Inclusion (K : Type) [Field K] where
  U : Type
  V : Type
  [uG : AddCommGroup U]
  [uM : Module K U]
  [uF : FiniteDimensional K U]
  [vG : AddCommGroup V]
  [vM : Module K V]
  [vF : FiniteDimensional K V]
  j : U →ₗ[K] V
  mono : Function.Injective j

attribute [instance] Inclusion.uG Inclusion.uM Inclusion.uF Inclusion.vG Inclusion.vM Inclusion.vF

namespace Inclusion
variable (d : Inclusion K)

def power : ℕ → Inclusion K
  | 0 => ⟨K,K,LinearMap.id,Function.injective_id⟩
  | m+1 => ⟨d.U ⊗[K] (power m).U,d.V ⊗[K] (power m).V,
    TensorProduct.map d.j (power m).j,tensor_inj d.mono (power m).mono⟩

def advance (i : ℕ) : (d.power (i+1)).U ≃ₗ[K] (d.power i).U ⊗[K] d.U :=
  TensorProduct.comm K _ _

variable (n : ℕ)
abbrev family (i : Fin n) := (d.power i.val).V
abbrev sum := ∀ i : Fin n, d.family n i

def enter (i : ℕ) : (d.power i).U →ₗ[K] d.sum n :=
  if h : i < n then (LinearMap.single K (d.family n) ⟨i,h⟩).comp (d.power i).j else 0

theorem enter_inj (i : ℕ) (hi : i < n) : Function.Injective (d.enter n i) := by
  unfold enter
  rw [dite_eq_left hi]
  exact (LinearMap.ker_eq_bot.mp (LinearMap.ker_single K (d.family n) ⟨i,hi⟩)).comp (d.power i).mono

def detect (i : Fin n) : End K (d.sum n) :=
  (LinearMap.single K (d.family n) i).comp (LinearMap.proj i)

theorem fixed (i : Fin n) : (d.detect n i).comp (d.enter n i.val) = d.enter n i.val := by
  unfold detect enter
  rw [dite_eq_left i.isLt,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (LinearMap.proj _),
    LinearMap.proj_comp_single_same,LinearMap.id_comp]

theorem orth (i k : Fin n) (h : k ≠ i) : (d.detect n i).comp (d.enter n k.val) = 0 := by
  unfold detect enter
  rw [dite_eq_left k.isLt,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (LinearMap.proj _),
    LinearMap.proj_comp_single_ne K (d.family n) i k h.symm,LinearMap.zero_comp,LinearMap.comp_zero]

end Inclusion

variable {P B : Type} [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [Nonempty B] {q : Matrix B P K} {g : Matrix P B K}

def package [FiniteDimensional K X] (u : Submodule K T) (f : u →ₗ[K] X)
    (hf : Function.Injective f) : Inclusion K :=
  { U := u, V := X, j := f, mono := hf, uF := Module.Finite.of_injective f hf }

def site (hg : q * g = 1) : Inclusion K := by
  let e := TensorProduct.congr (TensorProduct.lid K (P → K)) (TensorProduct.rid K (P → K))
  refine package (T := (K ⊗[K] K) × ((K ⊗[K] (P → K)) ⊗[K] Factors.S q K)) (X := (P → K) ⊗[K] (P → K)) (Fiber q K K) (e.toLinearMap.comp (underlying q K K)) (e.injective.comp (f := underlying q K K) ?_)
  apply insertImage_injective _ _ (Coev.matrix_conditions (L := K) (R := K) hg).2
  exact tensor_inj Function.injective_id (Submodule.subtype_injective _)

end LeanK6.Flag.TensorSlots

end
