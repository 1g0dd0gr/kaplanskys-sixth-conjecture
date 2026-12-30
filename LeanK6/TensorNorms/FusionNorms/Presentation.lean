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
public import LeanK6.TensorNorms.FusionNorms.Braiding
public import LeanK6.TensorNorms.FusionNorms.Closure

@[expose] public section

/-!
# Reindexing by permutations of tensor coordinates in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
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

def relabel (F : Type) [Field F] {A B : Type} (e : A ≃ B) : (A → F) ≃ₗ[F] (B → F) where
  toFun x b := x (e.symm b)
  invFun x a := x (e a)
  left_inv x := by funext i; simp only [e.symm_apply_apply]
  right_inv x := by funext i; simp only [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_vec {F A B : Type} [Field F] [Fintype A] [DecidableEq B]
    (e : A ≃ B) (x : A → F) :
    perm F e *ᵥ x = relabel F e x := by
  classical
  ext b
  simp [Matrix.mulVec,dotProduct,perm,relabel,← Equiv.symm_apply_eq e]

theorem paired_vec {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : Matrix C A F) (g : Matrix D B F) (x : (A → F) ⊗[F] (B → F)) :
    (f ⊗ₖ g) *ᵥ (Cross.coord F A B x) =
      Cross.coord F C D (TensorProduct.map f.mulVecLin g.mulVecLin x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,Matrix.mulVec_add,h,k]
  | tmul v w => exact Regular.kronecker_vector _ _ _ _

namespace Support
omit [∀ j, NeZero (d j)]
section
variable {u : Form b hb Λ U} {v : Form b hb Λ V} {z : Form b hb Λ Z} {w : Form b hb Λ W}
    {a : Matrix V.V U.V (Local p)} {c : Matrix W.V Z.V (Local p)}
    {l : Matrix U.V V.V (Local p)}

theorem act (ha : M.Support u v a) (x : U.V → K) :
    M.alpha u x ≤ M.alpha v (a *ᵥ x) := by
  obtain ⟨hf,hc⟩ := ha
  exact le_trans (by simpa using add_le_add_right hc (M.alpha u x) |>.trans_eq (add_comm _ _))
    (M.alpha_action u v ⟨a,hf⟩ x)

theorem iso (ha : M.Support u v a) (hl : M.Support v u l) (eq : l * a = 1)
    (x : U.V → K) : M.alpha v (a *ᵥ x) = M.alpha u x := by
  refine le_antisymm ?_ (ha.act x)
  exact (hl.act _).trans_eq (congrArg (M.alpha u)
    ((Matrix.mulVec_mulVec x l a).trans
      ((congrArg (fun m : Matrix U.V U.V K => m *ᵥ x) eq).trans (Matrix.one_mulVec x))))

theorem rename {e : U.V ≃ V.V} (ha : M.Support u v (perm K e))
    (hl : M.Support v u (perm K e.symm)) (x : U.V → K) :
    M.alpha v (relabel K e x) = M.alpha u x := by
  refine le_antisymm ?_ ?_
  · have h := hl.act (relabel K e x)
    rw [relabel_vec] at h
    exact h.trans_eq (congrArg (M.alpha u) ((relabel K e).symm_apply_apply x))
  · simpa only [relabel_vec] using ha.act x

end
end Support
end LeanK6.Power.Half.Double.Fus.Forgotten

end

/-! Column frames on an uncut stage. Left and right boundary coordinates
are kept explicitly when a slot is shrunk. -/
noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
attribute [local instance] tpFinite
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
local notation "nil₀" => Letter.empty b hb (read_valid b hb)
local notation "cc" => Cross.coord K

theorem perm_equiv {F A B : Type} [Field F] [Fintype A] [DecidableEq B] [DecidableEq A]
    (e : A ≃ B) : (perm F e).mulVecLin = (relabel F e).toLinearMap :=
  LinearMap.ext (relabel_vec e)

theorem perm_pair {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (e : A ≃ B) (f : C ≃ D) :
    perm F e ⊗ₖ perm F f = perm F (Equiv.prodCongr e f) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,perm,Equiv.prodCongr_apply]
  simp [Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> simp_all

theorem perm_tmul {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (e : A ≃ B) (f : C ≃ D) (x : (A → F) ⊗[F] (C → F)) :
    relabel F (Equiv.prodCongr e f) (Cross.coord F A C x) =
      Cross.coord F B D (TensorProduct.congr (relabel F e) (relabel F f) x) := by
  have h := paired_vec (perm F e) (perm F f) x
  rw [perm_pair,relabel_vec,perm_equiv,perm_equiv] at h
  exact h

theorem Support.rename_pair {u : Form b hb Λ U} {v : Form b hb Λ V}
    {z : Form b hb Λ Z} {w : Form b hb Λ W} {e : U.V ≃ V.V} {f : Z.V ≃ W.V}
    (hu : M.Support u v (perm K e)) (hv : M.Support v u (perm K e.symm))
    (hz : M.Support z w (perm K f)) (hw : M.Support w z (perm K f.symm))
    (x : (U.V → K) ⊗[K] (Z.V → K)) :
    M.alpha (v.tensor w) (cc V.V W.V (TensorProduct.congr (relabel K e) (relabel K f) x)) =
      M.alpha (u.tensor z) (cc U.V Z.V x) := by
  have h := hu.place hz
  have k := hv.place hw
  rw [perm_pair] at h k
  rw [← perm_tmul]
  exact h.rename k _

structure Scene (M : Forgotten b hb Λ) (u : Form b hb Λ U) (v : Form b hb Λ V)
    (S : Stage (ν p) (U.V → K) (V.V → K)) where
  L : Letter.{0} (matrixTable d) (read b)
  J : Letter.{0} (matrixTable d) (read b)
  l : Form b hb Λ L
  r : Form b hb Λ J
  src : ((L.V × U.V) → K) ≃ₗ[K] S.V
  tgt : ((V.V × J.V) → K) ≃ₗ[K] S.W
  src_nat : ∀ f l x, S.A.op f (src (cc L.V U.V (l ⊗ₜ[K] x))) = src (cc L.V U.V (l ⊗ₜ[K] f x))
  tgt_nat : ∀ f x r, S.B.op f (tgt (cc V.V J.V (x ⊗ₜ[K] r))) = tgt (cc V.V J.V (f x ⊗ₜ[K] r))
  joint : ∀ z, S.a (TensorProduct.congr src tgt z) =
    M.alpha ((l.tensor u).tensor (v.tensor r)) (cc (L.V × U.V) (V.V × J.V) z)
  ref : ∀ z, S.r (tgt z) = M.alpha (v.tensor r) z
end LeanK6.Power.Half.Double.Fus.Forgotten

end
