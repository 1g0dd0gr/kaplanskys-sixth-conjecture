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

public import LeanK6.TensorNorms.TensorWords.Extend

/-! # The extended norm agrees with the given word norms -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Exhaust LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker Matrix

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p
local notation "O" => W.obj hs L hb

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord
open LeanK6.Simple
variable {X Y Z T : Letter.{0} t (read b)}


namespace Model
open LeanK6.TraceBounds.External LeanK6.Flag.TensorSlots

omit [DecidableEq ι] in
theorem iso_eq {u v : Iso X Y} (hf : u.f = v.f) (hg : u.g = v.g) : u = v := by
  cases u
  cases v
  simp only [Iso.mk.injEq]
  exact ⟨hf,hg⟩

theorem tensor_base (u v : W S) :
    (base (hb := hb) (hs := hs) (L := L) u).tensor (base v) = base (u.tensor v) := by
  unfold tensor base
  congr 1
  exact iso_eq Matrix.one_kronecker_one Matrix.one_kronecker_one

theorem dual_base (u : W S) :
    (base (hb := hb) (hs := hs) (L := L) u).dual = base u.dual := by
  unfold dual base
  congr 1
  exact iso_eq Matrix.transpose_one Matrix.transpose_one

theorem sum_base {n : ℕ} (u : Fin n → W S) :
    sum (U := fun i => O (u i)) (fun i => base (u i)) = base (hb := hb) (hs := hs)
      (L := L) (.sum u) := by
  unfold sum base
  congr 1
  apply iso_eq
  · change ∑ i, insertCell (fun j => O (u j)) i *
      (1 * removeCell (fun j => O (u j)) i) = 1
    simp only [Matrix.one_mul,cells_total]
  · change ∑ i, insertCell (fun j => O (u j)) i * 1 *
      removeCell (fun j => O (u j)) i = 1
    simp only [Matrix.mul_one,cells_total]

variable [Fintype S] (A : Family L)

theorem atom_base (a : S) :
    atom (hb := hb) (hs := hs) A (L a) = base (hb := hb) (hs := hs) (L := L) (.atom a) := by
  classical
  have ex : ∃ c, L c = L a := ⟨a,rfl⟩
  have aux (c : S) (h : L c = L a) :
      (h ▸ (base (hb := hb) (hs := hs) (L := L) (.atom c) : Model hb hs L (L c))
        : Model hb hs L (L a)) = base (hb := hb) (hs := hs) (L := L) (.atom a) := by
    have hc : c = a := A.determine c a (h ▸ Iso.refl (L c))
    subst c
    rfl
  unfold atom
  rw [dite_eq_left ex]
  exact aux _ ex.choose_spec

theorem interpret_form (u : W S) :
    interpret hs A (W.form hs L hb u) = base u := by
  induction u with
  | atom a => exact atom_base A a
  | unit => rfl
  | tensor u v hu hv =>
    change (interpret hs A (W.form hs L hb u)).tensor (interpret hs A (W.form hs L hb v)) = _
    rw [hu,hv]
    exact tensor_base u v
  | dual u h =>
    change (interpret hs A (W.form hs L hb u)).dual = _
    rw [h]
    exact dual_base u
  | sum u ih =>
    change sum (U := fun i => O (u i)) (fun i => interpret hs A (W.form hs L hb (u i))) = _
    rw [funext ih]
    exact sum_base u

end Model

/-- Restricting the extension along the syntax of simple words recovers every
original norm, including the chosen bases on the atoms. -/
theorem System.extend_restrict [Fintype S] (M : System b hb hs L N) (A : Family L)
    (u v : W S) (f : Maps (O u) (O v)) :
    (M.extend A).r (W.form hs L hb u) (W.form hs L hb v) f = M.r u v f := by
  let val (x : Model hb hs L (O u)) (y : Model hb hs L (O v)) :=
    M.r x.word y.word (changeMap x.e y.e f)
  change val (Model.interpret hs A (W.form hs L hb u))
    (Model.interpret hs A (W.form hs L hb v)) = _
  rw [Model.interpret_form,Model.interpret_form]
  apply congrArg (M.r u v)
  apply Subtype.ext
  exact (Matrix.mul_one ((1 : Matrix (O v).V (O v).V K) * f.val)).trans
    (Matrix.one_mul f.val)

end LeanK6.AllWords
