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

public import LeanK6.TensorNorms.Filtrations.Braiding
public import LeanK6.TensorNorms.FusionNorms.Bounds

@[expose] public section

/-!
# Half-braidings on tensor factors and stability of the powers in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.Layout.left
  LeanK6.Flag.TensorSlots.State.sumWord


noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 58000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots.Site.FusSite
open LeanK6.Power.Half.Double.Fus (Dominant Labels)
open LeanK6.Flag.TensorSlots.Regular.Cover (orbit)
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
open LeanK6.Flag.TensorSlots.Regular.FusCover
variable {H : Type} [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t) {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (U V L R : Double.Letter.{0} t (read b)) {q : Matrix B U.V K} {g : Matrix U.V B K}
    (C : Action t K B) (hq : State.good U.R C q) (hg : q * g = 1)
local notation "pr" => Double.Letter.tensor b hb (read_valid b hb)
local notation "W₁" => pr U (State.contra b hb hs U)
local notation "unit₀" => Double.Letter.empty b hb (read_valid b hb)

theorem col_eq (z : U.V → K) (a : (Dominant.word b hb Λ).V) :
    (fun i => (column b hb Λ U z).val i a) =
      ∑ j, onto b hb Λ j a • (U.R.mat j *ᵥ z) := by
  ext i
  change (orbit b U z * onto b hb Λ) i a = _
  simp only [Matrix.mul_apply,orbit,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem col_sync {i : Z →ₗ[K] (U.V → K)} {j : Z →ₗ[K] (V.V → K)} (h : Sync U.R V.R i j)
    (z : Z) (a : (Dominant.word b hb Λ).V) :
    ∃ y, i y = (fun k => (column b hb Λ U (i z)).val k a) ∧ j y = (fun k => (column b hb Λ V (j z)).val k a) := by
  rw [col_eq,col_eq]
  exact h.weighted _ _

end LeanK6.Flag.TensorSlots.Site.FusSite

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 58000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots.Site.FusSite
open LeanK6.Power.Half.Double.Fus (Dominant Labels)
open LeanK6.Flag.TensorSlots.Regular.Cover (orbit)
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
open LeanK6.Flag.TensorSlots.Regular.FusCover
variable {H : Type} [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t) {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} t (read b))} [Dominant b hb Λ]
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (U V L R : Double.Letter.{0} t (read b)) {q : Matrix B U.V K} {g : Matrix U.V B K}
    (C : Action t K B) (hq : State.good U.R C q) (hg : q * g = 1)
local notation "pr" => Double.Letter.tensor b hb (read_valid b hb)
local notation "W₁" => pr U (State.contra b hb hs U)
local notation "unit₀" => Double.Letter.empty b hb (read_valid b hb)

include hq in
theorem col_slice (z : (L.V → K) ⊗[K] ((site hg).U ⊗[K] (R.V → K))) (l : L.V) (r : R.V)
    (g₁ : (Dominant.word b hb Λ).V) : ∃ y : Fiber q K K,
    (∀ a, oneStep b U hg y a =
      (column b hb Λ (pr L (pr W₁ R)) (sandwich L.V R.V (oneStep b U hg) z)).val (l,a,r) g₁) ∧
    Factors.ell q y =
      (column b hb Λ (pr L (pr unit₀ R)) (sandwich L.V R.V (rowStep q) z)).val (l,(),r) g₁ := by
  obtain ⟨v,hv,kv⟩ := col_sync b hb _ _ (wrap_sync b hb hs U L R C hq hg) z g₁
  obtain ⟨y,hy,ky⟩ := slice b L R (oneStep b U hg) (rowStep q) l r v
  exact ⟨y,fun a => (hy a).trans (congrFun hv (l,a,r)),(ky ()).trans (congrFun kv (l,(),r))⟩

end LeanK6.Flag.TensorSlots.Site.FusSite

end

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
open LeanK6.Flag.TensorSlots.Regular.Channels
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

namespace Support
variable {u : Form b hb Λ U} {v : Form b hb Λ V} {z : Form b hb Λ Z} {w : Form b hb Λ W}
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
    (u : Form b hb Λ P) : ∀ i, Form b hb Λ (Layout.power b hb hs P i)
  | 0 => .unit
  | i+1 => (u.tensor (u.dual hs)).tensor (power hs u i)

def xi (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb Λ P) (n : ℕ) : Form b hb Λ (Layout.xi b hb hs P n) :=
  .sum fun i : Fin n => power hs u i.val

def left (u : Form b hb Λ P) : ∀ i, Form b hb Λ (Layout.left b hb P i)
  | 0 => .unit
  | i+1 => .tensor u (left u i)

def tail (b : Basis (BlockIx d) K H) (hb : Fits b (matrixTable d))
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (P : Letter.{0} (matrixTable d) (read b)) (n : ℕ) : ℕ → Letter.{0} (matrixTable d) (read b)
  | 0 => Letter.empty b hb (read_valid b hb)
  | i+1 => Letter.tensor b hb (read_valid b hb) (tail b hb hs P n i)
      (Letter.tensor b hb (read_valid b hb) (State.contra b hb hs P) (Layout.xi b hb hs P n))

def right (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (u : Form b hb Λ P) (n : ℕ) : ∀ i, Form b hb Λ (tail b hb hs P n i)
  | 0 => .unit
  | i+1 => .tensor (right hs u n i) ((u.dual hs).tensor (xi hs u n))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))

include R balls full in
theorem admits {V : Type} [AddCommGroup V] [Module (Local p) V]
    (u : Form b hb Λ U) (i : V →ₗ[K] (U.V → K)) (hi : Function.Injective i)
    (h : Site.Stable U.R i) : Site.Admissible U.R i := by
  have emp : Supported U.R (LinearMap.range i) := by
    rintro a _ ⟨z,rfl⟩; exact h a z
  obtain ⟨e,_,hit,fix⟩ := M.projection u _ emp balls full
  exact Site.Admissible.of_projection U.R i hi e hit fix

include R hq in
theorem power_stable (u : Form b hb Λ P) (n : ℕ) (i : Fin n) :
    Site.Stable (xi₀ n).R
      ((insertCell (fun j : Fin n => pw j.val) i).mulVecLin.comp (Site.embed b hb hs P hg i.val)) :=
  (Site.stable b hb hs P C hq hg i.val).post _ (R.inc (fun j : Fin n => power hs u j.val) i).maps
end Ribbon
end LeanK6.Power.Half.Double.Fus.Forgotten

end
