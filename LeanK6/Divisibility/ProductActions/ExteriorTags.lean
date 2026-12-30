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

public import LeanK6.Divisibility.TensorProducts.Joint
public import LeanK6.TensorNorms.Filtrations.Tag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.Ultra
open scoped Kronecker
set_option maxHeartbeats 400000
set_option maxRecDepth 5500

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  {be : Basis (ι × ι) (Local p) HE} {hbe : Fits be (times t t)}
  (he : read be = grid (read b) (cop (read b)))
  (Y : Tag b hb)
local notation "K" => Local p

namespace Tag
def tileL : Tile b hb := ⟨Y.obj,_,Y.form,.unit⟩
def tileR : Tile b hb := ⟨_,Y.obj,.unit,Y.form⟩
def outL : Tag be hbe := ⟨_,Tile.display be hbe hs he (tileL Y)⟩
def outR : Tag be hbe := ⟨_,Tile.display be hbe hs he (tileR Y)⟩

theorem outL_mat (a c : ι) (i j : (outL (hbe:=hbe) hs he Y).V) :
    (outL (hbe:=hbe) hs he Y).act.mat (a,c) i j =
      counit (read b) c * Y.act.mat a i.1 j.1 := by
  rcases i with ⟨i,⟨⟩⟩; rcases j with ⟨j,⟨⟩⟩
  change (Y.act.mat a ⊗ₖ (counit (read b) c • (1 : Matrix Unit Unit K))) (i,()) (j,()) = _
  simp [mul_comm]

theorem outR_mat (a c : ι) (i j : (outR (hbe:=hbe) hs he Y).V) :
    (outR (hbe:=hbe) hs he Y).act.mat (a,c) i j =
      counit (read b) a * Y.act.mat c i.2 j.2 := by
  rcases i with ⟨⟨⟩,i⟩; rcases j with ⟨⟨⟩,j⟩
  change ((counit (read b) a • (1 : Matrix Unit Unit K)) ⊗ₖ Y.act.mat c) ((),i) ((),j) = _
  simp

theorem objects_ne (a : ι) (ha : counit (read b) a = 0) (hn : Y.act.mat a ≠ 0) :
    (outL (hbe:=hbe) hs he Y).obj ≠ (outR (hbe:=hbe) hs he Y).obj := by
  intro e
  obtain ⟨c,hc⟩ : ∃ c, counit (read b) c ≠ 0 := by
    by_contra! h
    have q := (read_valid b hb).2.2.1
    simp [h] at q
  have hzero : ∀ i j, (outR (hbe:=hbe) hs he Y).act.mat (a,c) i j = 0 := by
    intro i j
    rw [outR_mat,ha,zero_mul]
  have hzeroL : ∀ i j, (outL (hbe:=hbe) hs he Y).act.mat (a,c) i j = 0 := by
    change (fun U : Letter.{0} (times t t) (read be) => ∀ i j, U.R.mat (a,c) i j = 0)
      (outL (hbe:=hbe) hs he Y).obj
    rw [e]
    exact hzero
  apply hn
  ext i j
  have h := hzeroL (i,()) (j,())
  rw [outL_mat] at h
  exact (mul_eq_zero.mp h).resolve_left hc

variable (default : ∀ U : Letter.{0} (times t t) (read be), Cover hb hs he U)

def tiling (U : Letter.{0} (times t t) (read be)) : Cover hb hs he U := by
  classical
  exact if e : U = (outL (hbe:=hbe) hs he Y).obj then
    e.symm ▸ Cover.singleton hs he (tileL Y)
  else if e : U = (outR (hbe:=hbe) hs he Y).obj then
    e.symm ▸ Cover.singleton hs he (tileR Y)
  else default U

theorem tiling_L :
    tiling (hbe:=hbe) hs he Y default (outL (hbe:=hbe) hs he Y).obj =
      Cover.singleton hs he (tileL Y) := by simp [tiling]

theorem tiling_R (ne : (outL (hbe:=hbe) hs he Y).obj ≠ (outR (hbe:=hbe) hs he Y).obj) :
    tiling (hbe:=hbe) hs he Y default (outR (hbe:=hbe) hs he Y).obj =
      Cover.singleton hs he (tileR Y) := by simp [tiling,ne.symm]

end Tag


end LeanK6.TraceBounds.Stage
