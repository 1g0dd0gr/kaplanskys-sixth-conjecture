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

public import LeanK6.TensorNorms.Filtrations.Admissible

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 70000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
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
local notation "cc" => Cross.coord K
local notation "hv" => read_valid b hb
local notation "hr" => read_reverse b hb hs
variable {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
namespace Hop
open Ribbon

theorem cancel_vector {F A B : Type} [Field F] [Fintype A] [Fintype B]
    [DecidableEq A] {u : Matrix B A F} {v : Matrix A B F}
    (h : v * u = 1) (x : A → F) : v *ᵥ (u *ᵥ x) = x :=
  (Matrix.mulVec_mulVec x v u).trans
    ((congrArg (fun m : Matrix A A F => m *ᵥ x) h).trans (Matrix.one_mulVec x))

def across (R : M.Ribbon hs) (u : Form b hb U) (v : Form b hb V) :
    Hop M (u.tensor v) (v.tensor u) :=
  ⟨_,_,R.braid u v,R.unbraid u v,cancel_vector (inverse_left U.A V.R hr)⟩

def retreat (R : M.Ribbon hs) (u : Form b hb U) (v : Form b hb V) :
    Hop M (v.tensor u) (u.tensor v) :=
  ⟨_,_,R.unbraid u v,R.braid u v,cancel_vector (inverse_right U.A V.R hr)⟩

omit [∀ (j : Fin m), NeZero (d j)] in
theorem across_at (x : U.V → K) (y : V.V → K) :
    (across R u v).apply (cc _ _ (x ⊗ₜ[K] y)) =
       Site.front U.A hr V.R (x ⊗ₜ[K] y) := by
  simp only [Site.front,Cross.braid,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

omit [∀ (j : Fin m), NeZero (d j)] in
theorem retreat_at (w : Form b hb W) (x : V.V × W.V → K) (y : U.V → K) :
    (retreat R u (v.tensor w)).apply (cc _ _ (x ⊗ₜ[K] y)) =
       Site.route U.A hr V.R W.R hv (x ⊗ₜ[K] y) := by
  simp only [Site.route,Cross.braid,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
  rfl

def cell (R : M.Ribbon hs) (u : Form b hb P) {n} (i : Fin n) :
    Hop M (power hs u i.val) (xi hs u n) :=
  ⟨_,_,R.inc (U := fun a : Fin n => pw a.val) (fun a => power hs u a.val) i,
    R.proj (fun a => power hs u a.val) i,
    cancel_vector (Site.cell_same (fun a : Fin n => pw a.val) i)⟩
end Hop
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Hop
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
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
set_option synthInstance.maxSize 8192
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    (l : Form b hb L) (d₀ : Form b hb D) (j : Form b hb J) (z : Form b hb Z₀) (u : Form b hb P)
    {n : ℕ} (i : Fin n)
local notation "cc" => Cross.coord K
local notation "XB" => body (hb := hb) (hs := hs) (P := P) hg J n i.val
local notation "XF" => Site.front D.A hr P.R
local notation "core" => (power hs u i.val)
local notation "bulk" => (xi hs u n)
local notation "star₀" => (u.dual hs)

def inner :
    Hop M (((star₀).tensor core).tensor j) (j.tensor ((star₀).tensor bulk)) :=
  (((same R star₀).tensor (cell R u i)).tensor (same R j)).stitch
    (retreat R j ((star₀).tensor bulk))

theorem inner_at (q₀ : P.V → K) (v : ((site hg).power i.val).V) (r : J.V → K) :
    (inner R j u i).apply (cc _ _ (cc _ _ (q₀ ⊗ₜ[K] P₁ i.val v) ⊗ₜ[K] r)) =
      XB (q₀ ⊗ₜ[K] (v ⊗ₜ[K] r)) := by
  rw [inner,stitch_at,tensor_at,tensor_at,same_at,same_at,retreat_at,body,dite_eq_left i.isLt]
  rfl

def mantle :
    Hop M (((star₀).tensor core).tensor (j.tensor z)) ((j.tensor ((star₀).tensor bulk)).tensor z) :=
  (unassoc R _ _ _).stitch ((inner R j u i).tensor (same R z))

theorem mantle_at (q₀ : P.V → K) (v : ((site hg).power i.val).V) (r : J.V → K) (t : Z₀.V → K) :
    (mantle R j z u i).apply (cc _ _ (cc _ _ (q₀ ⊗ₜ[K] P₁ i.val v) ⊗ₜ[K] cc _ _ (r ⊗ₜ[K] t))) =
      cc _ _ (XB (q₀ ⊗ₜ[K] (v ⊗ₜ[K] r)) ⊗ₜ[K] t) := by
  rw [mantle,stitch_at,unassoc_at]
  erw [tensor_at (inner R j u i) (same R z),inner_at R hg j u i,same_at]
  rfl

end Hop
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
namespace Hop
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
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
set_option synthInstance.maxSize 8192
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    (l : Form b hb L) (d₀ : Form b hb D) (j : Form b hb J) (z : Form b hb Z₀) (u : Form b hb P)
    {n : ℕ} (i : Fin n)
local notation "cc" => Cross.coord K
local notation "XB" => body (hb := hb) (hs := hs) (P := P) hg J n i.val
local notation "XF" => Site.front D.A hr P.R
local notation "core" => (power hs u i.val)
local notation "bulk" => (xi hs u n)
local notation "star₀" => (u.dual hs)

def flank :
    Hop M (((u.tensor (star₀)).tensor core).tensor (j.tensor z))
      (u.tensor ((j.tensor ((star₀).tensor bulk)).tensor z)) :=
  (((assoc R _ _ _).tensor (same R (j.tensor z))).stitch (assoc R _ _ _)).stitch
    ((same R u).tensor (mantle R j z u i))

theorem flank_at (a q₀ : P.V → K) (v : ((site hg).power i.val).V) (r : J.V → K) (t : Z₀.V → K) :
    (flank R j z u i).apply
      (cc _ _ (cc _ _ (cc _ _ (a ⊗ₜ[K] q₀) ⊗ₜ[K] P₁ i.val v) ⊗ₜ[K] cc _ _ (r ⊗ₜ[K] t))) =
      cc _ _ (a ⊗ₜ[K] cc _ _ (XB (q₀ ⊗ₜ[K] (v ⊗ₜ[K] r)) ⊗ₜ[K] t)) := by
  rw [flank,stitch_at,stitch_at,tensor_at,assoc_at,same_at]
  erw [assoc_at (u := u) (v := (star₀).tensor core) (w := j.tensor z) R,
    tensor_at (same R u) (mantle R j z u i),same_at,mantle_at R hg j z u i]
  rfl

def head : Hop M ((l.tensor d₀).tensor u) (l.tensor (u.tensor d₀)) :=
  (assoc R _ _ _).stitch ((same R l).tensor (across R d₀ u))

theorem head_at (x : L.V → K) (d' : D.V → K) (a : P.V → K) :
    (head R l d₀ u).apply (cc _ _ (cc _ _ (x ⊗ₜ[K] d') ⊗ₜ[K] a)) =
      cc _ _ (x ⊗ₜ[K] XF (d' ⊗ₜ[K] a)) := by
  rw [head,stitch_at,assoc_at]
  erw [tensor_at (same R l) (across R d₀ u),same_at,across_at]
  rfl

def weave :
    Hop M ((l.tensor d₀).tensor (((u.tensor (star₀)).tensor core).tensor (j.tensor z)))
      ((l.tensor (u.tensor d₀)).tensor ((j.tensor ((star₀).tensor bulk)).tensor z)) :=
  (((same R _).tensor (flank R j z u i)).stitch (unassoc R _ _ _)).stitch
    ((head R l d₀ u).tensor (same R _))

theorem weave_at (x : L.V → K) (d' : D.V → K) (a q₀ : P.V → K) (v : ((site hg).power i.val).V)
    (r : J.V → K) (t : Z₀.V → K) :
    (weave R l d₀ j z u i).apply
      (cc _ _ (cc _ _ (x ⊗ₜ[K] d') ⊗ₜ[K]
        cc _ _ (cc _ _ (cc _ _ (a ⊗ₜ[K] q₀) ⊗ₜ[K] P₁ i.val v) ⊗ₜ[K] cc _ _ (r ⊗ₜ[K] t)))) =
      cc _ _ (cc _ _ (x ⊗ₜ[K] XF (d' ⊗ₜ[K] a)) ⊗ₜ[K] cc _ _ (XB (q₀ ⊗ₜ[K] (v ⊗ₜ[K] r)) ⊗ₜ[K] t)) := by
  rw [weave,stitch_at,stitch_at,tensor_at,same_at,flank_at]
  erw [unassoc_at (u := l.tensor d₀) (v := u) (w := (j.tensor ((star₀).tensor bulk)).tensor z) R,
    tensor_at (head R l d₀ u) (same R ((j.tensor ((star₀).tensor bulk)).tensor z)),head_at,same_at]
  rfl

end Hop
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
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
variable {T : Type} [AddCommGroup T] [Module F T]
    (s : (A → F) ⊗[F] (D → F) ≃ₗ[F] T)

omit [Fintype E] [DecidableEq E] in
theorem on_large
    (f g : T ⊗[F] Gate.Word F (B → F) (C → F) (((E → F) ⊗[F] (E → F)) ⊗[F] U) →ₗ[F] V)
    (h : ∀ a d b x y v c,
      f (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (((x ⊗ₜ[F] y) ⊗ₜ[F] v) ⊗ₜ[F] c))) =
      g (s (a ⊗ₜ[F] d) ⊗ₜ[F] (b ⊗ₜ[F] (((x ⊗ₜ[F] y) ⊗ₜ[F] v) ⊗ₜ[F] c)))) : f = g := by
  apply on_warp s
  intro a d b v c
  induction v using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,map_add,h₁,h₂]
  | tmul z v =>
    induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul,TensorProduct.tmul_add,map_add,h₁,h₂]
    | tmul x y => exact h a d b x y v c
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 82000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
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
    (d₀ : Form b hb D) (j : Form b hb J) (u : Form b hb P)
local notation "cc" => Cross.coord K
local notation "θ" => warp D.V J.V s
local notation "γ" => Gate.Thick (D.V → K) (J.V → K) hg
local notation "ϑ" => Gate.Thin (D.V → K) (J.V → K) hg
local notation "entry₀" => Gate.inside (D.V → K) (J.V → K)
local notation "bridge" => Gate.border (D.V → K) (J.V → K) hg
variable {n : ℕ} [Nonempty (Letter.tensor b hb (read_valid b hb) P D).V]
    [Nonempty (Letter.tensor b hb (read_valid b hb) J (Letter.tensor b hb (read_valid b hb)
      (State.contra b hb hs P) (Layout.xi b hb hs P n))).V]
    {S : Stage (ν p) (P.V × D.V → Local p) (J.V × P.V × (Layout.xi b hb hs P n).V → Local p)}
    (A : Scene M (u.tensor d₀) (j.tensor ((u.dual hs).tensor (xi hs u n))) S)
local notation "Ω" => door R C hq hg balls full u D J n
local notation "fold₀" => TensorProduct.congr A.src A.tgt
local notation "Θ" => warp D.V J.V A.rails
local notation "w₀" => mass hg A.rails A.l d₀ j A.r M hs u

def reflect (S : Stage (ν p) (U.V → K) (V.V → K)) (u : Form b hb U) (v : Form b hb V)
    (A : Scene M u v S) :=
  ((TensorProduct.congr A.src A.tgt).symm.trans (cc _ _)).toLinearMap.comp S.fold.toLinearMap

omit [∀ (j : Fin m), NeZero (d j)] in
theorem read_back {S : Stage (ν p) (U.V → K) (V.V → K)} {u : Form b hb U} {v : Form b hb V}
    (A : Scene M u v S) (t) :
    M.alpha ((A.l.tensor u).tensor (v.tensor A.r)) (reflect S u v A t) = S.delta t := by
  exact (A.joint ((TensorProduct.congr A.src A.tgt).symm (S.fold t))).symm.trans
    (congrArg S.a ((TensorProduct.congr A.src A.tgt).apply_symm_apply (S.fold t)))

theorem reflect_at [Nonempty U.V] [Nonempty V.V] {S : Stage (ν p) (U.V → K) (V.V → K)} {u : Form b hb U} {v : Form b hb V}
    (A : Scene M u v S) (a : A.L.V → K) (t : A.J.V → K) (x : U.V → K) (y : V.V → K) :
    reflect S u v A (A.rails (a ⊗ₜ[K] t) ⊗ₜ[K] (x ⊗ₜ[K] y)) =
      cc _ _ (cc _ _ (a ⊗ₜ[K] x) ⊗ₜ[K] cc _ _ (y ⊗ₜ[K] t)) := by
  simp only [reflect,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.trans_apply,
    A.rails_at,← TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply]

theorem loom_room (i : Fin n) :
    (Hop.weave R A.l d₀ j A.r u i).apply.comp (Θ (P₁ (i.val+1))).toLinearMap =
      (reflect S (u.tensor d₀) (j.tensor ((u.dual hs).tensor (xi hs u n))) A).comp (TensorProduct.map LinearMap.id ((Ω).room i.val)) := by
  apply on_large (E := P.V) (U := ((site hg).power i.val).V) A.rails
  intro x y a c e v f
  let g := reflect S (u.tensor d₀) (j.tensor ((u.dual hs).tensor (xi hs u n))) A
  let m := (Ω).room i.val
  let F := Hop.weave R A.l d₀ j A.r u i
  have left := congrArg F.apply (warp_at A.rails (P₁ (i.val+1)) x a f y ((c ⊗ₜ[K] e) ⊗ₜ[K] v))
  have h := (Ω).room_pure i.val a c e v f
  have p₁ := congrArg g (TensorProduct.map_tmul (LinearMap.id (R := K) (M := S.Out)) m
    (A.rails (x ⊗ₜ[K] y)) (a ⊗ₜ[K] (((c ⊗ₜ[K] e) ⊗ₜ[K] v) ⊗ₜ[K] f)))
  have p₂ := congrArg (fun t => g (A.rails (x ⊗ₜ[K] y) ⊗ₜ[K] t)) h
  exact (left.trans (Hop.weave_at R hg A.l d₀ j A.r u i x a c e v f y)).trans
    ((p₁.trans p₂).trans (reflect_at A x y _ _)).symm

theorem visible (i : ℕ) (hi : i < n) :
    w₀ (i+1) = S.delta ∘ TensorProduct.map LinearMap.id ((Ω).room i) := by
  funext t
  let f := Hop.weave R A.l d₀ j A.r u ⟨i,hi⟩
  have e := LinearMap.congr_fun (loom_room R C hq hg balls full d₀ j u A ⟨i,hi⟩) t
  exact (f.iso (Θ (P₁ (i+1)) t)).symm.trans
    ((congrArg (M.alpha ((A.l.tensor (u.tensor d₀)).tensor ((j.tensor ((u.dual hs).tensor (xi hs u n))).tensor A.r))) e).trans (read_back A _))
end Rack
end LeanK6.Power.Half.Double.Forgotten

end
