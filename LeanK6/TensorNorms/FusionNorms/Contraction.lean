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

public import LeanK6.TensorNorms.Filtrations.Contraction
public import LeanK6.TensorNorms.FusionNorms.Exterior

@[expose] public section

/-!
# Contraction of representatives in the word coordinates in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

/-!
Coordinates of an external slice of a tensor product word. The columns of the uncut
stage lie outside both residual words.
-/
noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F

abbrev Pack (A B C D E : Type) := ((A × B) × E × C × D)

def loom (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] (e : U ≃ₗ[F] (E → F)) :
    ((A → F) ⊗[F] (D → F)) ⊗[F] Gate.Word F (B → F) (C → F) U ≃ₗ[F]
      (Pack A B C D E → F) :=
  (TensorProduct.tensorTensorTensorComm F (A → F) (D → F) (B → F) (U ⊗[F] (C → F))).trans
    ((TensorProduct.congr (cf A B)
      ((TensorProduct.comm F (D → F) _).trans
        ((TensorProduct.assoc F U (C → F) (D → F)).trans
          ((TensorProduct.congr e (cf C D)).trans (cf E (C × D)))))).trans (cf _ _))

theorem loom_at (e : U ≃ₗ[F] (E → F)) (a : A → F) (b : B → F) (c : C → F) (d : D → F) (v : U) :
    loom A B C D e ((a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c))) =
      cf _ _ (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] cf E (C × D) (e v ⊗ₜ[F] cf C D (c ⊗ₜ[F] d))) := rfl

theorem on_loom {W : Type} [AddCommGroup W] [Module F W]
    (f g : ((A → F) ⊗[F] (D → F)) ⊗[F] Gate.Word F (B → F) (C → F) U →ₗ[F] W)
    (h : ∀ a d b v c, f ((a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c))) =
      g ((a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c)))) : f = g := by
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.inductionOn with
  | add _ _ q r => simp only [TensorProduct.add_tmul,map_add,q,r]
  | tmul a d =>
    induction y using TensorProduct.inductionOn with
    | add _ _ q r => simp only [TensorProduct.tmul_add,map_add,q,r]
    | tmul b z =>
      induction z using TensorProduct.inductionOn with
      | add _ _ q r => simp only [TensorProduct.tmul_add,map_add,q,r]
      | tmul v c => exact h a d b v c

end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F
variable {E' T : Type} [Fintype E'] [DecidableEq E'] [AddCommGroup T] [Module F T]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T)
    (e : U ≃ₗ[F] (E → F)) (e' : V ≃ₗ[F] (E' → F))
local notation "ins₀" => Gate.inside

def warp (B C : Type) [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T) (e : U ≃ₗ[F] (E → F)) :
    T ⊗[F] Gate.Word F (B → F) (C → F) U ≃ₗ[F] (Pack A B C D E → F) :=
  (TensorProduct.congr s.symm (LinearEquiv.refl F _)).trans (loom A B C D e)

theorem warp_at (a : A → F) (b : B → F) (c : C → F) (d : D → F) (v : U) :
    warp B C s e (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c))) =
      cf _ _ (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] cf E (C × D) (e v ⊗ₜ[F] cf C D (c ⊗ₜ[F] d))) := by
  rw [warp,LinearEquiv.trans_apply,TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply]
  rfl

theorem on_warp {W : Type} [AddCommGroup W] [Module F W]
    (f g : T ⊗[F] Gate.Word F (B → F) (C → F) U →ₗ[F] W)
    (h : ∀ a d b v c, f (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c))) =
      g (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (v ⊗ₜ[F] c)))) : f = g := by
  let a := TensorProduct.congr s (LinearEquiv.refl F (Gate.Word F (B → F) (C → F) U))
  have hh : f.comp a.toLinearMap = g.comp a.toLinearMap := by
    apply on_loom
    intro l r b v c
    exact h l r b v c
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := a.surjective z
  exact LinearMap.congr_fun hh x

def ribs (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (m : Matrix E' E F) : Matrix (Pack A B C D E') (Pack A B C D E) F :=
  (1 : Matrix (A × B) (A × B) F) ⊗ₖ (m ⊗ₖ (1 : Matrix (C × D) (C × D) F))

theorem warp_step (B C : Type) [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    (m : Matrix E' E F) (f : U →ₗ[F] V)
    (h : ∀ v, m *ᵥ e v = e' (f v)) :
    (ribs A B C D m).mulVecLin.comp (warp B C s e).toLinearMap =
      (warp B C s e').toLinearMap.comp
        (TensorProduct.map LinearMap.id (Gate.inside (B → F) (C → F) f)) := by
  apply on_warp s
  intro a d b v c
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap,
    warp_at,TensorProduct.map_tmul,LinearMap.id_apply,Gate.inside_pure,warp_at,
    Matrix.mulVecLin_apply,ribs,Regular.kronecker_vector,Regular.kronecker_vector,h,
    Matrix.one_mulVec,Matrix.one_mulVec]
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F
variable {T Y Z : Type} [AddCommGroup T] [Module F T] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T)
local notation "Start" => T ⊗[F] Gate.Word F (B → F) (C → F) (U ⊗[F] V)

theorem on_mix {M : Type} [AddCommGroup M] [Module F M] (f g : Start →ₗ[F] M)
    (h : ∀ a d b x v c,
      f (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] ((x ⊗ₜ[F] v) ⊗ₜ[F] c))) =
      g (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] ((x ⊗ₜ[F] v) ⊗ₜ[F] c)))) : f = g := by
  apply on_warp s
  intro a d b u c
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add,TensorProduct.add_tmul,map_add,h₁,h₂]
  | tmul x v => exact h a d b x v c

theorem mutual_range {M : Type} [AddCommGroup M] [Module F M]
    (f : M →ₗ[F] Y) (g : M →ₗ[F] Z)
    (h : Start →ₗ[F] Y) (k : Start →ₗ[F] Z)
    (both : ∀ a d b x v c, ∃ y,
      f y = h (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] ((x ⊗ₜ[F] v) ⊗ₜ[F] c))) ∧
      g y = k (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] ((x ⊗ₜ[F] v) ⊗ₜ[F] c))))
    (z : Start) : ∃ y, f y = h z ∧ g y = k z := by
  let S := LinearMap.range (f.prod g)
  have he : S.mkQ.comp (h.prod k) = 0 := by
    apply on_mix s
    intro a d b x v c
    obtain ⟨y,p,q⟩ := both a d b x v c
    rw [LinearMap.comp_apply,LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨y,Prod.ext p q⟩
  have h₁ := LinearMap.congr_fun he z
  rw [LinearMap.comp_apply,LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h₁
  obtain ⟨y,p⟩ := h₁
  exact ⟨y,congrArg Prod.fst p,congrArg Prod.snd p⟩
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F
variable {T Y Z : Type} [AddCommGroup T] [Module F T] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T)
local notation "Start" => T ⊗[F] Gate.Word F (B → F) (C → F) (U ⊗[F] V)
namespace Bundle
variable (B C : Type) [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {X : Type} [Fintype X] [DecidableEq X]
    (e : V ≃ₗ[F] (E → F)) (m : U →ₗ[F] V)
local notation "crossF" => Cross.coord F
local notation "sl" => Gate.inside (B → F) (C → F)

def carry :
    T ⊗[F] Gate.Word F (B → F) (C → F) U →ₗ[F] (Pack A B C D E → F) :=
  (warp B C s e).toLinearMap.comp (TensorProduct.map LinearMap.id (sl m))

variable {B C}

theorem carry_at (a : A → F) (b : B → F) (c : C → F) (d : D → F) (u : U) :
    carry s B C e m (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (u ⊗ₜ[F] c))) =
    cf _ _ (cf _ _ (a ⊗ₜ[F] b) ⊗ₜ[F] cf _ _ (e (m u) ⊗ₜ[F] cf _ _ (c ⊗ₜ[F] d))) := by
  rw [carry,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,Gate.inside_pure,
    LinearEquiv.coe_toLinearMap,warp_at]

def openMat (F A B C D X E : Type) [Field F] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq X] [DecidableEq E] :
    Matrix ((A × B) × X × E × C × D) (Pack A B C D (X × E)) F :=
  (1 : Matrix (A × B) (A × B) F) ⊗ₖ perm F (Equiv.prodAssoc X E (C × D))

def unitMat (F A B C D E : Type) [Field F] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] [DecidableEq E] :
    Matrix ((A × B) × Unit × E × C × D) (Pack A B C D E) F :=
  (1 : Matrix (A × B) (A × B) F) ⊗ₖ perm F (Equiv.punitProd (E × C × D)).symm

theorem open_at (a : A × B → F) (x : X → F) (v : E → F) (c : C × D → F) :
    openMat F A B C D X E *ᵥ cf _ _ (a ⊗ₜ[F] cf _ _ (cf _ _ (x ⊗ₜ[F] v) ⊗ₜ[F] c)) =
      cf _ _ (a ⊗ₜ[F] cf _ _ (x ⊗ₜ[F] cf _ _ (v ⊗ₜ[F] c))) := by
  rw [openMat,Regular.kronecker_vector,Matrix.one_mulVec,relabel_vec,shuffle_left]

theorem unit_at (a : A × B → F) (r : F) (v : E → F) (c : C × D → F) :
    unitMat F A B C D E *ᵥ cf _ _ (a ⊗ₜ[F] cf _ _ ((r • v) ⊗ₜ[F] c)) =
    cf _ _ (a ⊗ₜ[F] cf _ _ ((fun _ : Unit => r) ⊗ₜ[F] cf _ _ (v ⊗ₜ[F] c))) := by
  rw [unitMat,Regular.kronecker_vector,Matrix.one_mulVec,relabel_vec]
  suffices eq : relabel F (Equiv.punitProd (E × C × D)).symm (cf _ _ ((r • v) ⊗ₜ[F] c)) =
      cf _ _ ((fun _ : Unit => r) ⊗ₜ[F] cf _ _ (v ⊗ₜ[F] c)) by rw [eq]
  ext ⟨_,i,j⟩
  simp [relabel,Cross.coord_tmul,mul_assoc]

end Bundle
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F
variable {T Y Z : Type} [AddCommGroup T] [Module F T] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T)
local notation "Start" => T ⊗[F] Gate.Word F (B → F) (C → F) (U ⊗[F] V)
namespace Bundle
variable {X : Type} [Fintype X] [DecidableEq X]
    (i : U →ₗ[F] (X → F)) (j : U →ₗ[F] (Unit → F)) (d : U →ₗ[F] F)
    (e : Y ≃ₗ[F] (E → F)) (m : V →ₗ[F] Y)
    (e' : Z ≃ₗ[F] (X × E → F)) (m' : U ⊗[F] V →ₗ[F] Z)
    (r : U ⊗[F] V →ₗ[F] V)
local notation "sl" => Gate.inside (B → F) (C → F)
local notation "plus₁" => openMat F A B C D X E
local notation "plus₀" => unitMat F A B C D E

theorem coalesce (hi : ∀ u v, e' (m' (u ⊗ₜ[F] v)) = cf X E (i u ⊗ₜ[F] e (m v)))
    (hj : ∀ u, j u = fun _ => d u) (hr : ∀ u v, r (u ⊗ₜ[F] v) = d u • v)
    (z : Start) :
    ∃ y, Site.sandwich (A × B) (E × C × D) i y =
      plus₁ *ᵥ carry s B C e' m' z ∧
      Site.sandwich (A × B) (E × C × D) j y =
      plus₀ *ᵥ carry s B C e m (TensorProduct.map LinearMap.id (sl r) z) := by
  let f := (plus₁).mulVecLin.comp (carry s B C e' m')
  let g := (plus₀).mulVecLin.comp ((carry s B C e m).comp (TensorProduct.map LinearMap.id (sl r)))
  refine mutual_range s (Site.sandwich _ _ i) (Site.sandwich _ _ j) f g ?_ z
  intro a d' b x v c
  let k := cf _ _ (a ⊗ₜ[F] b)
  let t := cf _ _ (e (m v) ⊗ₜ[F] cf _ _ (c ⊗ₜ[F] d'))
  refine ⟨k ⊗ₜ[F] (x ⊗ₜ[F] t),?_,?_⟩
  · unfold f
    rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,carry_at,hi,open_at]
    rfl
  · change cf _ _ (k ⊗ₜ[F] cf _ _ (j x ⊗ₜ[F] t)) =
      plus₀ *ᵥ carry s B C e m (TensorProduct.map LinearMap.id (sl r)
        (s (a ⊗ₜ[F] d') ⊗ₜ[F] (b ⊗ₜ[F] ((x ⊗ₜ[F] v) ⊗ₜ[F] c))))
    rw [TensorProduct.map_tmul,LinearMap.id_apply,Gate.inside_pure,carry_at,hr,map_smul,map_smul,
      unit_at,hj]
end Bundle
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 82000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
set_option synthInstance.maxSize 8192
namespace Rack
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    {T : Type} [AddCommGroup T] [Module (Local p) T] (s : (L.V → Local p) ⊗[Local p] (Z₀.V → Local p) ≃ₗ[Local p] T)
    (l : Form b hb Λ L) (d₀ : Form b hb Λ D) (j : Form b hb Λ J) (z : Form b hb Λ Z₀) (u : Form b hb Λ P)
local notation "cc" => Cross.coord K
local notation "θ" => warp D.V J.V s
local notation "γ" => Gate.Thick (D.V → K) (J.V → K) hg
local notation "ϑ" => Gate.Thin (D.V → K) (J.V → K) hg
local notation "entry₀" => Gate.inside (D.V → K) (J.V → K)
local notation "bridge" => Gate.border (D.V → K) (J.V → K) hg

def mass (M : Forgotten b hb Λ) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb Λ P) (i : ℕ) : T ⊗[K] γ i → WithTop ℝ :=
  M.alpha ((l.tensor d₀).tensor ((power hs u i).tensor (j.tensor z))) ∘ θ (Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V) i)

theorem normalized (i : ℕ) : IsNorm (ν p) (mass hg s l d₀ j z M hs u i) :=
  (M.norm_alpha ((l.tensor d₀).tensor ((power hs u i).tensor (j.tensor z)))).pullback
    (θ (P₁ i)).toLinearMap (θ (P₁ i)).injective

include R in
theorem carry (i k : ℕ) (f : ((site hg).power i).V →ₗ[K] ((site hg).power k).V)
    (m : Matrix (pw k).V (pw i).V K) (c : ℝ)
    (hc : M.Cost (power hs u i) (power hs u k) m (c : WithTop ℝ))
    (he : ∀ x, m *ᵥ P₁ i x = P₁ k (f x)) :
    Gain c (mass hg s l d₀ j z M hs u i) (mass hg s l d₀ j z M hs u k)
      (TensorProduct.map LinearMap.id (entry₀ f)) := by
  have h := (hc.right (R.ident (j.tensor z))).left (R.ident (l.tensor d₀))
  intro x
  have v := h.alpha (θ (P₁ i) x)
  have h' := LinearMap.congr_fun (warp_step s (P₁ i) (P₁ k) D.V J.V m f he) x
  exact v.trans_eq (congrArg (M.alpha ((l.tensor d₀).tensor ((power hs u k).tensor (j.tensor z)))) h')

end Rack
end LeanK6.Power.Half.Double.Fus.Forgotten

end
