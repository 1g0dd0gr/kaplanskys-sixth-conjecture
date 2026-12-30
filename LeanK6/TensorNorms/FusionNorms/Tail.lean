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

public import LeanK6.TensorNorms.Filtrations.Recovery
public import LeanK6.TensorNorms.FusionNorms.Hexagon
public import LeanK6.TensorNorms.FusionNorms.Admissible

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 70000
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
local notation "cc" => Cross.coord K
local notation "hv" => read_valid b hb
local notation "hr" => read_reverse b hb hs
variable {u : Form b hb Λ U} {v : Form b hb Λ V} {w : Form b hb Λ W} {z : Form b hb Λ Z}
namespace Hop
open Ribbon

theorem cancel_vector {F A B : Type} [Field F] [Fintype A] [Fintype B]
    [DecidableEq A] {u : Matrix B A F} {v : Matrix A B F}
    (h : v * u = 1) (x : A → F) : v *ᵥ (u *ᵥ x) = x :=
  (Matrix.mulVec_mulVec x v u).trans
    ((congrArg (fun m : Matrix A A F => m *ᵥ x) h).trans (Matrix.one_mulVec x))

def across (R : M.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Hop M (u.tensor v) (v.tensor u) :=
  ⟨_,_,R.braid u v,R.unbraid u v,cancel_vector (inverse_left U.A V.R hr)⟩

def retreat (R : M.Ribbon hs) (u : Form b hb Λ U) (v : Form b hb Λ V) :
    Hop M (v.tensor u) (u.tensor v) :=
  ⟨_,_,R.unbraid u v,R.braid u v,cancel_vector (inverse_right U.A V.R hr)⟩

omit [∀ (j : Fin m), NeZero (d j)] [Dominant b hb Λ] in
theorem across_at (x : U.V → K) (y : V.V → K) :
    (across R u v).apply (cc _ _ (x ⊗ₜ[K] y)) =
       Site.front U.A hr V.R (x ⊗ₜ[K] y) := by
  simp only [Site.front,Cross.braid,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

omit [∀ (j : Fin m), NeZero (d j)] [Dominant b hb Λ] in
theorem retreat_at (w : Form b hb Λ W) (x : V.V × W.V → K) (y : U.V → K) :
    (retreat R u (v.tensor w)).apply (cc _ _ (x ⊗ₜ[K] y)) =
       Site.route U.A hr V.R W.R hv (x ⊗ₜ[K] y) := by
  simp only [Site.route,Cross.braid,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
  rfl

def cell (R : M.Ribbon hs) (u : Form b hb Λ P) {n} (i : Fin n) :
    Hop M (power hs u i.val) (xi hs u n) :=
  ⟨_,_,R.inc (U := fun a : Fin n => pw a.val) (fun a => power hs u a.val) i,
    R.proj (fun a => power hs u a.val) i,
    cancel_vector (Site.cell_same (fun a : Fin n => pw a.val) i)⟩

variable {L : Letter.{0} (matrixTable d) (read b)}
    (l : Form b hb Λ L) (d₀ : Form b hb Λ D) (j : Form b hb Λ J)
    (z : Form b hb Λ Z) (u₀ : Form b hb Λ P) (y : Form b hb Λ Y)

def regroup (l : Form b hb Λ L) (u : Form b hb Λ U) (v : Form b hb Λ V) (z : Form b hb Λ Z) :
    Hop M ((l.tensor u).tensor (v.tensor z)) (l.tensor ((u.tensor v).tensor z)) :=
  (assoc R l u (v.tensor z)).stitch ((same R l).tensor (unassoc R u v z))

def collect :
    Hop M (((u₀.tensor d₀).tensor (j.tensor y)).tensor z)
      (u₀.tensor ((d₀.tensor j).tensor (y.tensor z))) :=
  ((((assoc R u₀ d₀ (j.tensor y)).stitch ((same R u₀).tensor (unassoc R d₀ j y))).tensor
    (same R z)).stitch (assoc R u₀ ((d₀.tensor j).tensor y) z)).stitch
      ((same R u₀).tensor (assoc R (d₀.tensor j) y z))

def forward :
    Hop M (((u₀.tensor d₀).tensor (j.tensor y)).tensor z)
      (u₀.tensor ((y.tensor z).tensor (d₀.tensor j))) :=
  (collect R d₀ j z u₀ y).stitch ((same R u₀).tensor (across R (d₀.tensor j) (y.tensor z)))

def toRight :
    Hop M ((l.tensor (u₀.tensor d₀)).tensor ((j.tensor y).tensor z))
      (l.tensor (u₀.tensor (y.tensor (z.tensor (d₀.tensor j))))) :=
  (regroup R l (u₀.tensor d₀) (j.tensor y) z).stitch
    ((same R l).tensor ((forward R d₀ j z u₀ y).stitch
      ((same R u₀).tensor (assoc R y z (d₀.tensor j)))))

def spread :
    Hop M ((d₀.tensor u₀).tensor (y.tensor j)) ((u₀.tensor y).tensor (d₀.tensor j)) :=
  ((((assoc R d₀ u₀ (y.tensor j)).stitch ((same R d₀).tensor (unassoc R u₀ y j))).stitch
    (unassoc R d₀ (u₀.tensor y) j)).stitch
      ((across R d₀ (u₀.tensor y)).tensor (same R j))).stitch (assoc R (u₀.tensor y) d₀ j)

def behind :
    Hop M (((u₀.tensor y).tensor (d₀.tensor j)).tensor z)
      (u₀.tensor (y.tensor (z.tensor (d₀.tensor j)))) :=
  ((assoc R (u₀.tensor y) (d₀.tensor j) z).stitch
    ((same R (u₀.tensor y)).tensor (across R (d₀.tensor j) z))).stitch
      (assoc R u₀ y (z.tensor (d₀.tensor j)))

def place :
    Hop M ((l.tensor (d₀.tensor u₀)).tensor ((y.tensor j).tensor z))
      (l.tensor (u₀.tensor (y.tensor (z.tensor (d₀.tensor j))))) :=
  (regroup R l (d₀.tensor u₀) (y.tensor j) z).stitch
    ((same R l).tensor (((spread R d₀ j u₀ y).tensor (same R z)).stitch
      (behind R d₀ j z u₀ y)))

def separate :
    Hop M ((l.tensor (d₀.tensor u₀)).tensor ((y.tensor j).tensor z))
      ((l.tensor (u₀.tensor d₀)).tensor ((j.tensor y).tensor z)) :=
  ((same R l).tensor (across R d₀ u₀)).tensor ((retreat R j y).tensor (same R z))

theorem forward_m :
    (forward R d₀ j z u₀ y).m = Tail.forward hv D.A J.A P.R Y.R Z.R := by
  exact congrArg (fun a : Matrix (P.V × (D.V × J.V) × (Y.V × Z.V))
      (((P.V × D.V) × (J.V × Y.V)) × Z.V) K => ((1 : Matrix P.V P.V K) ⊗ₖ
      cross (D.A.tensor hv J.A) (Y.R.tensor hv Z.R)) * a)
    (Tail.gather_perms («K» := K) (V := D.V) (W := J.V) (U := Y.V) (Z := P.V) (R := Z.V))

def toMatrix : Matrix (P.V × (Y.V × Z.V) × (D.V × J.V))
    (((P.V × D.V) × (J.V × Y.V)) × Z.V) K := (forward R d₀ j z u₀ y).m

theorem forward_natural (v : Form b hb Λ V) (w : Form b hb Λ W)
    (a : arrows (Y.R.tensor hv Z.R) (V.R.tensor hv W.R)) :
    ((1 : Matrix P.V P.V K) ⊗ₖ (a.val ⊗ₖ (1 : Matrix (D.V × J.V) (D.V × J.V) K))) *
      toMatrix R d₀ j z u₀ y = toMatrix R d₀ j w u₀ v *
        (perm K (Tail.gather D.V J.V V.V P.V W.V).symm * ((1 : Matrix P.V P.V K) ⊗ₖ
          ((1 : Matrix (D.V × J.V) (D.V × J.V) K) ⊗ₖ a.val)) *
            perm K (Tail.gather D.V J.V Y.V P.V Z.V)) := by
  have h₁ : toMatrix R d₀ j z u₀ y = Tail.forward hv D.A J.A P.R Y.R Z.R :=
    forward_m R d₀ j z u₀ y
  have h₂ : toMatrix R d₀ j w u₀ v = Tail.forward hv D.A J.A P.R V.R W.R :=
    forward_m R d₀ j w u₀ v
  rw [h₁,h₂]
  exact Tail.forward_natural hv D.A J.A P.R Y.R Z.R V.R W.R a.val a.property

set_option maxHeartbeats 650000 in
theorem toRight_separate :
    (toRight R l d₀ j z u₀ y).m * (separate R l d₀ j z u₀ y).m =
      (place R l d₀ j z u₀ y).m := by
  have h := Tail.right_commutes (L := L.V) hv hr D.A J.A P.R Y.R Z.R
  rw [← forward_m R d₀ j z u₀ y,← Tail.spread_perms] at h
  exact h

theorem toRight_at (x : (L.V × D.V × P.V) × ((Y.V × J.V) × Z.V) → K) :
    (toRight R l d₀ j z u₀ y).apply ((separate R l d₀ j z u₀ y).apply x) =
      (place R l d₀ j z u₀ y).apply x :=
  (Matrix.mulVec_mulVec x _ _).trans (congrArg (fun m => m *ᵥ x)
    (toRight_separate R l d₀ j z u₀ y))

end Hop
end LeanK6.Power.Half.Double.Fus.Forgotten
end
