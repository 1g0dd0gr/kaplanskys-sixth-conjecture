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

public import LeanK6.TensorNorms.Filtrations.Entry

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

/-! The columns of a full matrix slot are the external tensor factor. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Slot
variable {K E V X : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    (A : Slot K E V) (c : X ⊗[K] E ≃ₗ[K] V)
    (h : ∀ (m : End K E) (x : X) (e : E), A.op m (c (x ⊗ₜ[K] e)) = c (x ⊗ₜ[K] m e))
include h in
def framing : X →ₗ[K] A.columns where
  toFun x := ⟨c.toLinearMap.comp (TensorProduct.mk K X E x),fun m e => h m x e⟩
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change c ((x + y) ⊗ₜ[K] z) = c (x ⊗ₜ[K] z) + c (y ⊗ₜ[K] z)
    rw [TensorProduct.add_tmul,map_add]
  map_smul' a x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change c ((a • x) ⊗ₜ[K] z) = a • c (x ⊗ₜ[K] z)
    rw [← TensorProduct.smul_tmul',map_smul]

variable [FiniteDimensional K E]
include h in
theorem framing_eq (z : X ⊗[K] E) :
    TensorProduct.map (A.framing c h) LinearMap.id z =
      (TensorProduct.comm K _ _) (A.factor.symm (c z)) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add,map_add,map_add,map_add,a,b]
  | tmul x e =>
    have he : A.factor.symm (c (x ⊗ₜ[K] e)) = e ⊗ₜ[K] A.framing c h x :=
      A.factor.symm_apply_eq.mpr rfl
    rw [he,TensorProduct.map_tmul,TensorProduct.comm_tmul,LinearMap.id_apply]

variable [Nontrivial E]
include h in
def frame : X ≃ₗ[K] A.columns := by
  let t := c.trans (A.factor.symm.trans (TensorProduct.comm K _ _))
  have H : Function.Bijective (TensorProduct.map (A.framing c h) (@LinearMap.id K E _ _ _)) := by
    rw [show ⇑(TensorProduct.map (A.framing c h) (@LinearMap.id K E _ _ _)) = t from
      funext (A.framing_eq c h)]
    exact t.bijective
  exact LinearEquiv.ofBijective (A.framing c h) ⟨Present.inj _ H.1,Present.onto_map _ H.2⟩

include h in
theorem frame_apply (x : X) (e : E) :
    (A.frame c h x).val e = c (x ⊗ₜ[K] e) := rfl
end Slot
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 360000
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
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
local notation "nil₀" => Letter.empty b hb (read_valid b hb)
local notation "cc" => Cross.coord K
namespace Scene
variable {u : Form b hb U} {v : Form b hb V}
    {S : Stage (ν p) (U.V → Local p) (V.V → Local p)} (Z : Scene M u v S)
    [Nonempty U.V] [Nonempty V.V]

def axis : (Z.L.V → K) ≃ₗ[K] S.A.columns :=
  S.A.frame ((cc Z.L.V U.V).trans Z.src) Z.src_nat

def back : (Z.J.V → K) ≃ₗ[K] S.B.columns :=
  S.B.frame ((TensorProduct.comm K _ _).trans ((cc V.V Z.J.V).trans Z.tgt))
    (by intro f r y; simpa only [LinearEquiv.trans_apply,TensorProduct.comm_tmul] using Z.tgt_nat f y r)

omit [∀ (j : Fin m), NeZero (d j)] [Nonempty V.V] in
theorem axis_at (l : Z.L.V → K) (x : U.V → K) :
    (Z.axis l).val x = Z.src (cc _ _ (l ⊗ₜ[K] x)) := rfl

omit [∀ (j : Fin m), NeZero (d j)] [Nonempty U.V] in
theorem back_at (r : Z.J.V → K) (y : V.V → K) :
    (Z.back r).val y = Z.tgt (cc _ _ (y ⊗ₜ[K] r)) := rfl

def rails : (Z.L.V → K) ⊗[K] (Z.J.V → K) ≃ₗ[K] S.Out :=
  (TensorProduct.congr Z.axis Z.back).trans S.split.symm

theorem rails_at (l : Z.L.V → K) (r : Z.J.V → K) (x : U.V → K) (y : V.V → K) :
    S.fold (Z.rails (l ⊗ₜ[K] r) ⊗ₜ[K] (x ⊗ₜ[K] y)) =
      Z.src (cc _ _ (l ⊗ₜ[K] x)) ⊗ₜ[K] Z.tgt (cc _ _ (y ⊗ₜ[K] r)) := by
  rw [rails,LinearEquiv.trans_apply,TensorProduct.congr_tmul,S.fold_apply,Z.axis_at,Z.back_at]
end Scene
end LeanK6.Power.Half.Double.Forgotten

end

/-! Word coordinates before cutting at a single site. -/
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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

abbrev Word (K D J V : Type) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup J] [Module K J] [AddCommGroup V] [Module K V] := D ⊗[K] (V ⊗[K] J)

def inside (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (f : V →ₗ[K] W) : Word K D J V →ₗ[K] Word K D J W :=
  (f.rTensor J).lTensor D

theorem inside_pure (f : V →ₗ[K] W) (d : D) (v : V) (j : J) :
    inside D J f (d ⊗ₜ[K] (v ⊗ₜ[K] j)) = d ⊗ₜ[K] (f v ⊗ₜ[K] j) := by
  rw [inside,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul]

theorem inside_comp (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (f : V →ₗ[K] W) (g : U →ₗ[K] V) :
    (inside D J f).comp (inside D J g) = inside D J (f.comp g) := by
  rw [inside,inside,inside,LinearMap.rTensor_comp,LinearMap.lTensor_comp]

theorem inside_id (D J V : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    [AddCommGroup V] [Module K V] :
    inside D J (@LinearMap.id K V _ _ _) = LinearMap.id := by
  rw [inside,LinearMap.rTensor_id,LinearMap.lTensor_id]

def arrange (P D J V : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    [AddCommGroup V] [Module K V] :
    Word K D J ((((P → K) ⊗[K] (P → K)) ⊗[K] V)) ≃ₗ[K]
      (D ⊗[K] (P → K)) ⊗[K] ((P → K) ⊗[K] (V ⊗[K] J)) :=
  (TensorProduct.congr (LinearEquiv.refl K D)
    ((TensorProduct.assoc K _ V J).trans (TensorProduct.assoc K _ _ _))).trans
      (TensorProduct.assoc K _ _ _).symm

omit [Fintype P] [DecidableEq P] in
theorem arrange_pure (d : D) (x y : P → K) (v : V) (j : J) :
    arrange P D J V (d ⊗ₜ[K] (((x ⊗ₜ[K] y) ⊗ₜ[K] v) ⊗ₜ[K] j)) =
      (d ⊗ₜ[K] x) ⊗ₜ[K] (y ⊗ₜ[K] (v ⊗ₜ[K] j)) := by
  simp only [arrange,LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul,LinearEquiv.refl_apply]

def room (i : ℕ) : Word K D J ((site hg).power (i+1)).V →ₗ[K] E ⊗[K] F :=
  (TensorProduct.map G.front.toLinearMap (G.body i)).comp
    (arrange P D J ((site hg).power i).V).toLinearMap

theorem room_pure (i : ℕ) (d : D) (x y : P → K) (v : ((site hg).power i).V) (j : J) :
    G.room i (d ⊗ₜ[K] (((x ⊗ₜ[K] y) ⊗ₜ[K] v) ⊗ₜ[K] j)) =
      G.front (d ⊗ₜ[K] x) ⊗ₜ[K] G.body i (y ⊗ₜ[K] (v ⊗ₜ[K] j)) := by
  erw [room,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  erw [arrange_pure d x y v j,TensorProduct.map_tmul]
  rfl

def Spans : Prop := ∀ i : Fin n, ∀ x, G.detect i x ∈ LinearMap.range (G.body i.val)

theorem room_project (h : G.Spans) (i : Fin n) : ∃ r : E ⊗[K] F →ₗ[K] Word K D J ((site hg).power (i.val+1)).V,
    r.comp (G.room i.val) = LinearMap.id ∧
      (G.room i.val).comp r = TensorProduct.map LinearMap.id (G.detect i) := by
  obtain ⟨a,ha,hb⟩ := Site.cut_inverse (G.body i.val) (G.inj _ i.isLt) (G.detect i)
    (h i) (by rintro _ ⟨x,rfl⟩; exact G.fix i x)
  let w := arrange P D J ((site hg).power i.val).V (K := K)
  refine ⟨w.symm.toLinearMap.comp (TensorProduct.map G.front.symm.toLinearMap a),?_,?_⟩
  · erw [room,LinearMap.comp_assoc,← LinearMap.comp_assoc _ _ (TensorProduct.map _ _),
      ← TensorProduct.map_comp,ha,LinearEquiv.symm_comp,TensorProduct.map_id,LinearMap.id_comp]
    exact LinearEquiv.symm_comp w
  · erw [room,LinearMap.comp_assoc,← LinearMap.comp_assoc _ w.symm.toLinearMap,
      LinearEquiv.comp_symm,LinearMap.id_comp,← TensorProduct.map_comp,hb,
      LinearEquiv.comp_symm]
end Gate
end LeanK6.Flag.TensorSlots

end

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
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
abbrev Space (S : Stage w E F) (D J V : Type) [AddCommGroup D] [Module K D]
    [AddCommGroup J] [Module K J] [AddCommGroup V] [Module K V] :=
  L S D ⊗[K] ((V ⊗[K] J) ⊗[K] S.B.columns)

def deck (S : Stage w E F) (D J V : Type) [AddCommGroup D] [Module K D]
    [AddCommGroup J] [Module K J] [AddCommGroup V] [Module K V] :
    S.Out ⊗[K] Word K D J V ≃ₗ[K] Space S D J V :=
  (TensorProduct.comm K _ _).trans
    ((TensorProduct.congr (LinearEquiv.refl K _) S.split).trans
      (TensorProduct.tensorTensorTensorComm K D (V ⊗[K] J) S.A.columns S.B.columns))

omit [FiniteDimensional K D] [FiniteDimensional K J] in
theorem deck_at (l : S.A.columns) (r : S.B.columns) (d : D) (v : V) (j : J) :
    deck S D J V (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] (v ⊗ₜ[K] j))) =
      (d ⊗ₜ[K] l) ⊗ₜ[K] ((v ⊗ₜ[K] j) ⊗ₜ[K] r) := by
  simp only [deck,LinearEquiv.trans_apply,TensorProduct.comm_tmul,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply,TensorProduct.tensorTensorTensorComm_tmul]

def dispatch (i : ℕ) : Space S D J ((site hg).power (i+1)).U →ₗ[K] Space S D J ((site hg).power i).U :=
  (drop q (L S D) (G.letter.R S i)).comp
    (Tower.shift (G.letter.shift S) (L S D) i).toLinearMap

omit [FiniteDimensional K E] [FiniteDimensional K F] [FiniteDimensional K D] in
theorem shift_at (i : ℕ) (x : Fiber q K K) (v : ((site hg).power i).U) (j : J) (r : S.B.columns) :
    G.letter.shift S i ((((x ⊗ₜ[K] v) ⊗ₜ[K] j) ⊗ₜ[K] r)) =
      ((v ⊗ₜ[K] j) ⊗ₜ[K] r) ⊗ₜ[K] x := by
  change TensorProduct.rightComm K _ _ _
    (TensorProduct.congr ((TensorProduct.assoc K _ _ _).trans (TensorProduct.comm K _ _))
      (LinearEquiv.refl K S.B.columns) (((x ⊗ₜ[K] v) ⊗ₜ[K] j) ⊗ₜ[K] r)) = _
  simp only [TensorProduct.congr_tmul,LinearEquiv.trans_apply,LinearEquiv.refl_apply,
    TensorProduct.assoc_tmul,TensorProduct.comm_tmul,TensorProduct.rightComm_tmul]

theorem dispatch_at (i : ℕ) (d : L S D) (x : Fiber q K K) (v : ((site hg).power i).U)
    (j : J) (r : S.B.columns) :
    G.dispatch S i (d ⊗ₜ[K] (((x ⊗ₜ[K] v) ⊗ₜ[K] j) ⊗ₜ[K] r)) =
      Factors.ell q x • (d ⊗ₜ[K] ((v ⊗ₜ[K] j) ⊗ₜ[K] r)) := by
  have h := Tower.shift_pure (G.letter.shift S) i d ((v ⊗ₜ[K] j) ⊗ₜ[K] r) x
  have hw := (G.letter.shift S i).symm_apply_eq.mpr (G.shift_at S i x v j r).symm
  erw [hw] at h
  exact h
end Gate
end LeanK6.Flag.TensorSlots

end
