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

public import LeanK6.TensorNorms.Filtrations.Site
public import LeanK6.TensorNorms.Filtrations.Bounds

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.Layout.left
  LeanK6.Flag.TensorSlots.State.sumWord

/-! Stability of the graph of the cut scalar with arbitrary exterior tensor factors. -/
noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 58000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots.Site
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped TensorProduct Kronecker
attribute [local instance] tpFinite
variable {K P Q B D : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
    {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {U : Action t K P} {R : Action t K Q} {C : Action t K B} {E : Action t K D}

def Sync (U : Action t K P) (C : Action t K B) (i : V →ₗ[K] (P → K))
    (j : V →ₗ[K] (B → K)) : Prop :=
  ∀ a v, ∃ y, i y = U.mat a *ᵥ i v ∧ j y = C.mat a *ᵥ j v

namespace Sync
variable {i : V →ₗ[K] (P → K)} {j : V →ₗ[K] (B → K)}
    {f : W →ₗ[K] (Q → K)} {g : W →ₗ[K] (D → K)}

theorem same (U : Action t K P) : Sync U U LinearMap.id LinearMap.id :=
  fun _ _ => ⟨_,rfl,rfl⟩

theorem tensor (h : Sync U C i j) (k : Sync R E f g) (hx : Valid t x) :
    Sync (U.tensor hx R) (C.tensor hx E) (boxed i f) (boxed j g) := by
  intro a v
  induction v using TensorProduct.inductionOn with
  | add _ _ H G =>
    obtain ⟨y,hy,ky⟩ := H
    obtain ⟨z,hz,kz⟩ := G
    exact ⟨y+z,by rw [map_add,map_add,hy,hz,Matrix.mulVec_add],
      by rw [map_add,map_add,ky,kz,Matrix.mulVec_add]⟩
  | tmul v w =>
    choose Y hy ky using fun a => h a v
    choose Z hz kz using fun a => k a w
    refine ⟨∑ b, ∑ c, comul x a b c • (Y b ⊗ₜ[K] Z c),?_,?_⟩
    all_goals
      simp only [map_sum,map_smul,boxed,LinearMap.comp_apply,TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap,hy,hz,ky,kz,Action.tensor,combine_apply,Matrix.sum_mulVec,
        Matrix.smul_mulVec,Regular.kronecker_vector]

theorem weighted (h : Sync U C i j) (s : ι → K) (v : V) :
    ∃ y, i y = ∑ a, s a • (U.mat a *ᵥ i v) ∧ j y = ∑ a, s a • (C.mat a *ᵥ j v) := by
  choose Y hy ky using fun a => h a v
  exact ⟨∑ a, s a • Y a,by simp only [map_sum,map_smul,hy],by simp only [map_sum,map_smul,ky]⟩
end Sync
end LeanK6.Flag.TensorSlots.Site

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 58000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots.Site
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped TensorProduct Kronecker
attribute [local instance] tpFinite
variable {K P Q B D : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
    {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {U : Action t K P} {R : Action t K Q} {C : Action t K B} {E : Action t K D}
open Regular.Cover
variable {H : Type} [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (U V L R : Double.Letter.{0} t (read b)) {q : Matrix B U.V K} {g : Matrix U.V B K}
    (C : Action t K B) (hq : State.good U.R C q) (hg : q * g = 1)
local notation "pr" => Double.Letter.tensor b hb (read_valid b hb)
local notation "W₁" => pr U (State.contra b hb hs U)
local notation "unit₀" => Double.Letter.empty b hb (read_valid b hb)

theorem col_eq (z : U.V → K) (a : ι × ι) :
    (fun i => (column b hb U z).val i a) =
      ∑ j, onto b j a • (U.R.mat j *ᵥ z) := by
  ext i
  change (orbit b U z * onto b) i a = _
  simp only [Matrix.mul_apply,orbit,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem col_sync {i : Z →ₗ[K] (U.V → K)} {j : Z →ₗ[K] (V.V → K)} (h : Sync U.R V.R i j)
    (z : Z) (a : ι × ι) :
    ∃ y, i y = (fun k => (column b hb U (i z)).val k a) ∧ j y = (fun k => (column b hb V (j z)).val k a) := by
  rw [col_eq,col_eq]
  exact h.weighted _ _

def rowStep {P : Type} [Fintype P] [DecidableEq P] (q : Matrix B P K) :
    Fiber q K K →ₗ[K] (Unit → K) where
  toFun x _ := Factors.ell q x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

include hq in
theorem tensor_sync :
    Sync (W₁).R (unit₀).R (oneStep b U hg) (rowStep q) := by
  intro a z
  obtain ⟨y,hy,he⟩ := step_action b hb hs U C hq hg a z
  refine ⟨y,hy,?_⟩
  ext i; cases i
  have eval (w : Fiber q K K) (j : Unit) : rowStep q w j = Factors.ell q w := rfl
  simp [Double.Letter.empty,ActWord.empty,Matrix.mulVec,dotProduct,Matrix.one_apply,eval]
  exact he

def sandwich (P D : Type) [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
    (f : Z →ₗ[K] (Q → K)) :
    (P → K) ⊗[K] (Z ⊗[K] (D → K)) →ₗ[K] (P × Q × D → K) :=
  boxed LinearMap.id (boxed f LinearMap.id)

include hq in
theorem wrap_sync :
    Sync (pr L (pr W₁ R)).R (pr L (pr unit₀ R)).R
      (sandwich L.V R.V (oneStep b U hg)) (sandwich L.V R.V (rowStep q)) :=
  (Sync.same L.R).tensor
    ((tensor_sync b hb hs U C hq hg).tensor (Sync.same R.R) (read_valid b hb))
    (read_valid b hb)
end LeanK6.Flag.TensorSlots.Site

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 58000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots.Site
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped TensorProduct Kronecker
attribute [local instance] tpFinite
variable {K P Q B D : Type} [Field K] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
    {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    {ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {U : Action t K P} {R : Action t K Q} {C : Action t K B} {E : Action t K D}
open Regular.Cover
variable {H : Type} [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (U V L R : Double.Letter.{0} t (read b)) {q : Matrix B U.V K} {g : Matrix U.V B K}
    (C : Action t K B) (hq : State.good U.R C q) (hg : q * g = 1)
local notation "pr" => Double.Letter.tensor b hb (read_valid b hb)
local notation "W₁" => pr U (State.contra b hb hs U)
local notation "unit₀" => Double.Letter.empty b hb (read_valid b hb)

theorem slice (i : Z →ₗ[K] (P → K)) (j : Z →ₗ[K] (Q → K))
    (l : L.V) (r : R.V) (z : (L.V → K) ⊗[K] (Z ⊗[K] (R.V → K))) :
    ∃ x : Z, (∀ a, i x a = sandwich L.V R.V i z (l,a,r)) ∧
        (∀ a, j x a = sandwich L.V R.V j z (l,a,r)) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k =>
    obtain ⟨x,hx,kx⟩ := h
    obtain ⟨y,hy,ky⟩ := k
    exact ⟨x+y,by intro; simp only [map_add,Pi.add_apply,hx,hy],
      by intro; simp only [map_add,Pi.add_apply,kx,ky]⟩
  | tmul a v =>
    induction v using TensorProduct.inductionOn with
    | add _ _ h k =>
      obtain ⟨x,hx,kx⟩ := h
      obtain ⟨y,hy,ky⟩ := k
      exact ⟨x+y,by intro; simp only [TensorProduct.tmul_add,map_add,Pi.add_apply,hx,hy],
        by intro; simp only [TensorProduct.tmul_add,map_add,Pi.add_apply,kx,ky]⟩
    | tmul x d =>
      refine ⟨(a l * d r) • x,?_,?_⟩
      all_goals
        intro k
        simp only [sandwich,boxed,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,TensorProduct.map_tmul,
          LinearMap.id_apply,Cross.coord_tmul,map_smul,Pi.smul_apply,smul_eq_mul]
        ring

include hq in
theorem col_slice (z : (L.V → K) ⊗[K] ((site hg).U ⊗[K] (R.V → K))) (l : L.V) (r : R.V)
    (g₁ : ι × ι) : ∃ y : Fiber q K K,
    (∀ a, oneStep b U hg y a =
      (column b hb (pr L (pr W₁ R)) (sandwich L.V R.V (oneStep b U hg) z)).val (l,a,r) g₁) ∧
    Factors.ell q y =
      (column b hb (pr L (pr unit₀ R)) (sandwich L.V R.V (rowStep q) z)).val (l,(),r) g₁ := by
  obtain ⟨v,hv,kv⟩ := col_sync b hb _ _ (wrap_sync b hb hs U L R C hq hg) z g₁
  obtain ⟨y,hy,ky⟩ := slice b L R (oneStep b U hg) (rowStep q) l r v
  exact ⟨y,fun a => (hy a).trans (congrFun hv (l,a,r)),(ky ()).trans (congrFun kv (l,(),r))⟩

end LeanK6.Flag.TensorSlots.Site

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
namespace Slot
variable {K E V W Y : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Y] [Module K Y] (A : Slot K E V)

theorem carry (i : W →ₗ[K] V) (hi : Function.Injective i) (k : Y →ₗ[K] W)
    (h : A.Preserves i) (g : A.Preserves (i.comp k)) :
    ∃ B : Slot K E W, B.Preserves k ∧ ∀ f x, A.op f (i x) = i (B.op f x) := by
  have stable : A.Stable (LinearMap.range i) := by
    rintro m _ ⟨x,rfl⟩
    obtain ⟨f,hf⟩ := h m
    exact ⟨f x,(LinearMap.congr_fun hf x).symm⟩
  let e := LinearEquiv.ofInjective i hi
  let B := (A.sub stable).rotate e
  have natural (f x) : A.op f (i x) = i (B.op f x) :=
    congrArg Subtype.val (((A.sub stable).rotate_apply e f x).symm)
  refine ⟨B,?_,natural⟩
  intro f
  obtain ⟨d,hd⟩ := g f
  refine ⟨d,LinearMap.ext fun x => hi ?_⟩
  rw [LinearMap.comp_apply,← natural]
  exact LinearMap.congr_fun hd x

theorem preserves_iso (i : W →ₗ[K] V) (h : A.Preserves i) (e : Y ≃ₗ[K] W) :
    A.Preserves (i.comp e.toLinearMap) := by
  intro m
  obtain ⟨g,hg⟩ := h m
  refine ⟨e.symm.toLinearMap.comp (g.comp e.toLinearMap),?_⟩
  ext x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hg (e x)

theorem preserves_idem (i : W →ₗ[K] V) (r : V →ₗ[K] W) (h : r.comp i = LinearMap.id)
    (g : ∀ m, (A.op m).comp (i.comp r) = (i.comp r).comp (A.op m)) :
    A.Preserves i := by
  intro m
  refine ⟨r.comp ((A.op m).comp i),?_⟩
  have e := congrArg (fun u : V →ₗ[K] V => u.comp i) (g m)
  simp only [LinearMap.comp_assoc,h,LinearMap.comp_id] at e
  exact e
end Slot
end LeanK6.Flag.TensorSlots

end

/-! Move the remaining right tensor factor past any submodule, using
naturality only in the module argument of the half-braiding. -/
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Site
open Matrix LeanK6.Power.Half LeanK6.GroundField
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : LeanK6.GroundField.Slot ι → K}
    {s : ι → ι → K} {Z V W : Type} [Fintype Z] [Fintype V] [DecidableEq Z] [DecidableEq V]
    [AddCommGroup W] [Module K W]

theorem cut_inverse {U : Type} [AddCommGroup U] [Module K U] (i : W →ₗ[K] U)
    (hi : Function.Injective i) (e : End K U)
    (hit : ∀ x, e x ∈ LinearMap.range i) (fix : ∀ x ∈ LinearMap.range i, e x = x) :
    ∃ r : U →ₗ[K] W, r.comp i = LinearMap.id ∧ i.comp r = e := by
  let a := LinearEquiv.ofInjective i hi
  let r := a.symm.toLinearMap.comp (e.codRestrict (LinearMap.range i) hit)
  have h : i.comp r = e := LinearMap.ext fun x =>
    congrArg Subtype.val (a.apply_symm_apply ⟨e x,hit x⟩)
  refine ⟨r,LinearMap.ext fun x => hi ?_,h⟩
  exact (LinearMap.congr_fun h (i x)).trans (fix _ (LinearMap.mem_range_self _ _))

def Admissible (B : Action t K V) (i : W →ₗ[K] (V → K)) : Prop :=
  ∃ r : (V → K) →ₗ[K] W, r.comp i = LinearMap.id ∧ Cross.Linear B B (i.comp r)

theorem Admissible.of_projection (B : Action t K V) (i : W →ₗ[K] (V → K))
    (hi : Function.Injective i) (e : arrows B B)
    (hit : ∀ x, e.val *ᵥ x ∈ LinearMap.range i)
    (fix : ∀ x ∈ LinearMap.range i, e.val *ᵥ x = x) :
    Admissible B i := by
  obtain ⟨r,hr,he⟩ := cut_inverse i hi e.val.mulVecLin hit fix
  refine ⟨r,hr,?_⟩
  rw [he]
  intro h
  rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,e.property h]

variable (A : Coaction x Z) (hs : ReverseLaw t x s) (B : Action t K V)

theorem slide (i : W →ₗ[K] (V → K)) (hi : Admissible B i) :
    (Cross.rawRight K Z V).Preserves
      ((Cross.braid A hs B).symm.toLinearMap.comp (i.rTensor (Z → K))) := by
  obtain ⟨r,hr,hf⟩ := hi
  let C := (Cross.rawRight K Z V).rotate (Cross.braid A hs B).symm
  have h : C.Preserves (i.rTensor (Z → K)) := by
    refine C.preserves_idem _ (r.rTensor (Z → K)) ?_ ?_
    · rw [← LinearMap.rTensor_comp,hr,LinearMap.rTensor_id]
    · intro f
      rw [← LinearMap.rTensor_comp]
      exact LinearMap.ext (Cross.inclusion A hs B B hf f)
  intro m
  obtain ⟨z,hz⟩ := h m
  refine ⟨z,LinearMap.ext fun x => ?_⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap]
  rw [← Slot.rotate_apply]
  exact congrArg (Cross.braid A hs B).symm (LinearMap.congr_fun hz x)

end Site
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels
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

namespace Support
variable {u : Form b hb U} {v : Form b hb V} {z : Form b hb Z} {w : Form b hb W}
    {a : Matrix V.V U.V (Local p)} {c : Matrix W.V Z.V (Local p)}
    {l : Matrix W.V V.V (Local p)}

theorem stitch (hl : M.Support v w l) (ha : M.Support u v a) :
    M.Support u w (l * a) :=
  (show M.Cost v w l 0 from hl).pre ha

theorem place (ha : M.Support u v a) (hc : M.Support z w c) :
    M.Support (u.tensor z) (v.tensor w) (a ⊗ₖ c) :=
  (show M.Cost u v a 0 from ha).right hc
end Support

namespace Ribbon

def power (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb P) : ∀ i, Form b hb (Layout.power b hb hs P i)
  | 0 => .unit
  | i+1 => (u.tensor (u.dual hs)).tensor (power hs u i)

def xi (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb P) (n : ℕ) : Form b hb (Layout.xi b hb hs P n) :=
  .sum fun i : Fin n => power hs u i.val

def left (u : Form b hb P) : ∀ i, Form b hb (Layout.left b hb P i)
  | 0 => .unit
  | i+1 => .tensor u (left u i)

def tail (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Letter.{0} (matrixTable d) (read b)) (n : ℕ) : ℕ → Letter.{0} (matrixTable d) (read b)
  | 0 => Letter.empty b hb (read_valid b hb)
  | i+1 => Letter.tensor b hb (read_valid b hb) (tail b hb hs P n i)
      (Letter.tensor b hb (read_valid b hb) (State.contra b hb hs P) (Layout.xi b hb hs P n))

def right (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb P) (n : ℕ) : ∀ i, Form b hb (tail b hb hs P n i)
  | 0 => .unit
  | i+1 => .tensor (right hs u n i) ((u.dual hs).tensor (xi hs u n))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))

include R balls full in
theorem admits {V : Type} [AddCommGroup V] [Module (Local p) V]
    (u : Form b hb U) (i : V →ₗ[K] (U.V → K)) (hi : Function.Injective i)
    (h : Site.Stable U.R i) : Site.Admissible U.R i := by
  have emp : Supported U.R (LinearMap.range i) := by
    rintro a _ ⟨z,rfl⟩; exact h a z
  obtain ⟨e,_,hit,fix⟩ := M.projection u _ emp balls full
  exact Site.Admissible.of_projection U.R i hi e hit fix

include R hq in
theorem power_stable (u : Form b hb P) (n : ℕ) (i : Fin n) :
    Site.Stable (xi₀ n).R
      ((insertCell (fun j : Fin n => pw j.val) i).mulVecLin.comp (Site.embed b hb hs P hg i.val)) :=
  (Site.stable b hb hs P C hq hg i.val).post _ (R.inc (fun j : Fin n => power hs u j.val) i).maps
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

end
