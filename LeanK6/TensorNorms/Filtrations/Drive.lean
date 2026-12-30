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
public import LeanK6.TensorNorms.Filtrations.Operations

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.State.sumWord
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.Layout.left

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
open Matrix LeanK6.GroundField LeanK6.Power.Half
open scoped Kronecker
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
    {x : LeanK6.GroundField.Slot ι → K}
    {n : ℕ} (U : Fin n → Double.Letter.{0} t x)
    {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    {s : ι → ι → K} (A : Coaction x J) (hs : ReverseLaw t x s)
    (Q : Action t K P) (hx : Valid t x)

local notation "R" => Double.Letter.R (State.sumWord U)

omit [DecidableEq ι] in
theorem shield_hit {V : Type} [AddCommGroup V] [Module K V] (i : Fin n)
    (e : V ≃ₗ[K] ((U i).V → K)) (x : (P × (State.sumWord U).V) → K) :
    ∃ y, boxed LinearMap.id ((Double.insertCell U i).mulVecLin.comp e.toLinearMap) y =
      (shield U P i).mulVecLin x := by
  obtain ⟨v,rfl⟩ := (Cross.coord K P (State.sumWord U).V).surjective x
  induction v using TensorProduct.inductionOn with
  | add _ _ a b =>
    obtain ⟨s,hs⟩ := a
    obtain ⟨t,ht⟩ := b
    exact ⟨s+t,by rw [map_add,map_add,map_add,hs,ht]⟩
  | tmul p z =>
    refine ⟨p ⊗ₜ[K] e.symm ((Double.removeCell U i).mulVecLin z),?_⟩
    simp only [boxed,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply,Matrix.mulVecLin_apply,shield,Regular.kronecker_vector,
      Matrix.one_mulVec,Matrix.mulVec_mulVec]

theorem det_hit {V : Type} [AddCommGroup V] [Module K V] (i : Fin n)
    (e : V ≃ₗ[K] ((U i).V → K)) (x : (J × P × (State.sumWord U).V) → K) :
    (detector U A (s := s) Q hx i).mulVecLin x ∈ LinearMap.range
      (rear A hs Q R hx LinearMap.id ((Double.insertCell U i).mulVecLin.comp e.toLinearMap)) := by
  obtain ⟨v,rfl⟩ := (route A hs Q R hx).surjective x
  rw [det_route]
  induction v using TensorProduct.inductionOn with
  | add _ _ a b =>
    rw [map_add,map_add]
    exact Submodule.add_mem _ a b
  | tmul p z =>
    obtain ⟨y,hy⟩ := shield_hit U i e p
    refine ⟨TensorProduct.assoc K _ _ _ (y ⊗ₜ[K] z),?_⟩
    simp only [rear,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
      LinearMap.rTensor_tmul,hy]

end Site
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
    {U V W Z P X D J : Letter.{0} (matrixTable d) (read b)}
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
    {S : Stage (ν p) (U.V → Local p) (V.V → Local p)} (Y : Scene M u v S)

omit [∀ (j : Fin m), NeZero (d j)] in
theorem target_op (f : Matrix V.V V.V K) (x : (V.V × Y.J.V) → K) :
    S.B.op f.mulVecLin (Y.tgt x) = Y.tgt ((f ⊗ₖ (1 : Matrix Y.J.V Y.J.V K)) *ᵥ x) := by
  obtain ⟨z,rfl⟩ := (cc V.V Y.J.V).surjective x
  rw [paired_vec,Matrix.mulVecLin_one]
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul y r => rw [TensorProduct.map_tmul,LinearMap.id_apply,Y.tgt_nat]

omit [∀ (j : Fin m), NeZero (d j)] in
theorem joint_op (f : Matrix V.V V.V K)
    (x : ((Y.L.V × U.V) → K) ⊗[K] ((V.V × Y.J.V) → K)) :
    TensorProduct.map LinearMap.id (S.B.op f.mulVecLin) (TensorProduct.congr Y.src Y.tgt x) =
      TensorProduct.congr Y.src Y.tgt (TensorProduct.map LinearMap.id
        ((f ⊗ₖ (1 : Matrix Y.J.V Y.J.V K)).mulVecLin) x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul y r =>
    rw [TensorProduct.congr_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.congr_tmul,
      LinearMap.id_apply,LinearMap.id_apply]
    exact congrArg (fun t => Y.src y ⊗ₜ[K] t) (Y.target_op f r)

include R Y in
theorem protects (f : Matrix V.V V.V K) (hf : M.Support v v f) :
    Gain 0 S.r S.r (S.B.op f.mulVecLin) ∧
      Gain 0 S.a S.a (TensorProduct.map LinearMap.id (S.B.op f.mulVecLin)) := by
  have ft := hf.place (R.ident Y.r)
  constructor
  · intro x
    obtain ⟨x,rfl⟩ := Y.tgt.surjective x
    rw [Y.target_op,Y.ref,Y.ref,WithTop.coe_zero,zero_add]
    exact ft.act x
  · intro x
    obtain ⟨x,rfl⟩ := (TensorProduct.congr Y.src Y.tgt).surjective x
    rw [Y.joint_op,Y.joint,Y.joint,WithTop.coe_zero,zero_add]
    have h := ((R.ident (Y.l.tensor u)).place ft).act (cc _ _ x)
    rw [paired_vec,Matrix.mulVecLin_one] at h
    exact h
end Scene
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 380000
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
namespace Ribbon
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

include R hq balls full in
theorem spans (u : Form b hb P) (D J : Letter.{0} (matrixTable d) (read b)) (n : ℕ) :
    (R.door C hq hg balls full u D J n).Spans := by
  intro i x
  change (glass (hb := hb) (hs := hs) (P := P) J n i).mulVecLin x ∈
    LinearMap.range (body (hs := hs) (hb := hb) (P := P) hg J n i.val)
  rw [body,dite_eq_left i.isLt]
  exact Site.det_hit (fun j : Fin n => pw j.val) J.A hr (Q).R hv i (P₁ i.val) x

include R hq balls full in
theorem shielded (u : Form b hb P) (d₀ : Form b hb D) (j : Form b hb J) (n : ℕ)
    {S : Stage (ν p) ((P.V × D.V) → K) ((J.V × P.V × (xi₀ n).V) → K)}
    (Y : Scene M (u.tensor d₀) (j.tensor ((u.dual hs).tensor (xi hs u n))) S) :
    (R.door C hq hg balls full u D J n).letter.Integral S :=
  fun i => Y.protects R _ (R.glass_cost u j n i)
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 550000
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

theorem rules (x : Form b hb X) : (Ω).Rules S (M.aux hs x u) M.C w₀ where
  law := normalized (hs := hs) (M := M) hg A.rails A.l d₀ j A.r u
  visible := visible R C hq hg balls full d₀ j u A
  up i _ := insertable R hg A.rails A.l d₀ j A.r u i
  lift := projectable R C hq hg balls full A.rails A.l d₀ j A.r u n
  bend i _ := bendable R C hq hg A.rails A.l d₀ j A.r u i x

include A in
theorem apply_rules (x : Form b hb X) (hn : 0 < n)
    {S₁ : Stage (ν p) (P.V × D.V → K) (J.V × P.V × (xi₀ n).V → K)}
    (path : S.Path S₁) : Nonempty (LeanK6.Flag.TensorSlots.Letter.Operations (M.aux hs x u) M.C
      (Ω).letter S₁) := by
  let : Nonempty (P.V × D.V) := ‹Nonempty (Letter.tensor b hb (read_valid b hb) P D).V›
  let : Nonempty (J.V × P.V × (xi₀ n).V) :=
    ‹Nonempty (Letter.tensor b hb (read_valid b hb) J (Letter.tensor b hb (read_valid b hb)
        (State.contra b hb hs P) (Layout.xi b hb hs P n))).V›
  let : Nontrivial ((P.V × D.V → K) ⊗[K] (J.V × P.V × (xi₀ n).V → K)) := by
    apply (Module.finrank_pos_iff (R := K)).mp
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos (Module.finrank_pos_iff.mpr inferInstance) (Module.finrank_pos_iff.mpr inferInstance)
  exact (rules R C hq hg balls full d₀ j u A x).operations (R.spans C hq hg balls full u D J n)
    (R.shielded C hq hg balls full u d₀ j n A) hn balls full path
end Rack
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 380000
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
namespace Ribbon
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
set_option synthInstance.maxSize 8192
variable (x : Form b hb X) (u : Form b hb P) (n : ℕ) (hn : 0 < n)
local notation "ln" => Layout.left b hb P
local notation "rn" => tail b hb hs P n
local notation "ρ₀" => capRate b hb hs P n
local notation "Z₁" => M.aux hs x u

include hg in
omit [∀ (j : Fin m), NeZero (d j)] [Fintype B] in
theorem actual_ne : Nonempty P.V := by
  by_contra! he
  obtain ⟨i⟩ := ‹Nonempty B›
  have h := congrArg (fun a => a i i) hg
  simp [Matrix.mul_apply] at h

omit [∀ (j : Fin m), NeZero (d j)] in
theorem prefix_ne (h : Nonempty P.V) (m : ℕ) : Nonempty (ln m).V := by
  induction m with
  | zero => exact ⟨PUnit.unit⟩
  | succ m ih => exact ⟨(Classical.choice h,Classical.choice ih)⟩

include hn in
omit [∀ (j : Fin m), NeZero (d j)] in
theorem suffix_ne (h : Nonempty P.V) (m : ℕ) : Nonempty (rn m).V := by
  have z : (xi₀ n).V := ⟨⟨0,hn⟩,PUnit.unit⟩
  induction m with
  | zero => exact ⟨PUnit.unit⟩
  | succ m ih => exact ⟨(Classical.choice ih,Classical.choice h,z)⟩

include hn in
omit [∀ (j : Fin m), NeZero (d j)] in
theorem capRate_pos (h : Nonempty P.V) : 0 < ρ₀ := by
  let : Nonempty (xi₀ n).V := ⟨⟨⟨0,hn⟩,PUnit.unit⟩⟩
  unfold capRate
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h)) 2)
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr inferInstance))
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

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
variable {u : Form b hb U} {v : Form b hb V} {w : Form b hb W} {z : Form b hb Z}
    {S : Stage (ν p) ((U.V × V.V) → Local p) ((W.V × Z.V) → Local p)}

include R in
def advance (Y : Scene M (u.tensor v) (w.tensor z) S) :
    Scene M v w (S.shrink (Site.leftSlot K U.V V.V) (Site.rightSlot K W.V Z.V)) where
  L := pr Y.L U
  J := pr Z Y.J
  l := Y.l.tensor u
  r := z.tensor Y.r
  src := (relabel K (Equiv.prodAssoc Y.L.V U.V V.V)).trans Y.src
  tgt := (relabel K (Equiv.prodAssoc W.V Z.V Y.J.V).symm).trans Y.tgt
  src_nat := next_axis (A := Y.L.V) (B := U.V) (C := V.V) (e := Y.src) Y.src_nat
  tgt_nat := next_back (A := W.V) (B := Z.V) (C := Y.J.V) (e := Y.tgt) Y.tgt_nat
  joint x := by
    have h := TensorProduct.congr_congr (σ₁₃ := RingHom.id K) (σ₃₁ := RingHom.id K)
      Y.src Y.tgt (relabel K (Equiv.prodAssoc Y.L.V U.V V.V))
      (relabel K (Equiv.prodAssoc W.V Z.V Y.J.V).symm) x
    refine (congrArg S.a h.symm).trans ?_
    exact (Y.joint (TensorProduct.congr (relabel K (Equiv.prodAssoc Y.L.V U.V V.V))
          (relabel K (Equiv.prodAssoc W.V Z.V Y.J.V).symm) x)).trans
        (Support.rename_pair (R.assoc Y.l u v).1 (R.assoc Y.l u v).2
          (R.assoc w z Y.r).2 (R.assoc w z Y.r).1 x)
  ref x := (Y.ref _).trans ((R.assoc w z Y.r).2.rename (R.assoc w z Y.r).1 x)
end Scene
end LeanK6.Power.Half.Double.Forgotten

end

noncomputable section
set_option maxHeartbeats 380000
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
namespace Ribbon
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
set_option synthInstance.maxSize 8192
variable (x : Form b hb X) (u : Form b hb P) (n : ℕ) (hn : 0 < n)
local notation "ln" => Layout.left b hb P
local notation "rn" => tail b hb hs P n
local notation "ρ₀" => capRate b hb hs P n
local notation "Z₁" => M.aux hs x u

include R hq hg balls full hn in
theorem drive (m : ℕ) {S : Stage (ν p) ((ln m).V → K) ((rn m).V → K)}
    (A : Scene M (left u m) (right hs u n m) S) : Program Z₁ q n M.C ρ₀ m S := by
  induction m with
  | zero => exact .stop _
  | succ m ih =>
    have hp : Nonempty P.V := actual_ne (P := P) hg
    let : Nonempty (pr P (ln m)).V := prefix_ne (hb := hb) hp (m+1)
    let : Nonempty (pr (rn m) (pr Q (xi₀ n))).V := suffix_ne (hb := hb) (hs := hs) n hn hp (m+1)
    let V := left u m
    let W := right hs u n m
    let G := R.door C hq hg balls full u (ln m) (rn m) n
    refine Program.next G.letter (R.shielded C hq hg balls full u V W n A) ?_ ?_
    · intro T path _
      exact Rack.apply_rules R C hq hg balls full V W u A x hn path
    · exact ih (Scene.advance R (u := u) (v := V) (w := W)
        (z := (u.dual hs).tensor (xi hs u n)) A)
end Ribbon
end LeanK6.Power.Half.Double.Forgotten

end
