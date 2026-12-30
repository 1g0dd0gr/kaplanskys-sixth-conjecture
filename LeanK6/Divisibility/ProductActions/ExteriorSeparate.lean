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

public import LeanK6.Divisibility.ProductActions.ExteriorTags
public import LeanK6.Algebra.Splittings.Dominance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.TraceBounds.External LeanK6.Ultra LeanK6.LocalBridge LeanK6.TraceBounds.Center

variable {K : Type} [Field K] {n : ℕ} {d m : Fin n → ℕ} {x : Slot (BlockIx d) → K}

theorem offdiag_counit (hx : Valid (matrixTable d) x)
    (J : Fin n) (a b : Fin (d J)) (ne : a ≠ b) :
    counit x ⟨J,a,b⟩ = 0 := by
  have h := hx.2.2.2.1 (⟨J,a,b⟩ : BlockIx d) ⟨J,a,b⟩
  have h' : b.val ≠ a.val := fun z => ne (Fin.ext z.symm)
  simp [matrixTable,h'] at h
  exact h

theorem rho_offdiag (J : Fin n) (a b : Fin (d J)) (k : Fin (m J)) :
    rho K m (⟨J,a,b⟩ : BlockIx d) ≠ 0 := by
  intro h
  have e := congrArg (fun M : Matrix (Coord d m) (Coord d m) K =>
    M (⟨⟨J,a⟩,k⟩ : Coord d m) (⟨⟨J,b⟩,k⟩ : Coord d m)) h
  change rho K m (⟨J,a,b⟩ : BlockIx d) ⟨⟨J,a⟩,k⟩ ⟨⟨J,b⟩,k⟩ = 0 at e
  rw [rho_entry] at e
  simp [atomCoeff] at e

variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
  {b : Basis (BlockIx d) (Local p) H} {hb : Fits b (matrixTable d)}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  {be : Basis (BlockIx d × BlockIx d) (Local p) HE} {hbe : Fits be (times (matrixTable d) (matrixTable d))}
  (he : read be = grid (read b) (cop (read b)))
  (Y : Tag b hb)

theorem Tag.objects_ne_of_rho (e : Y.V ≃ Coord d m)
    (hY : ∀ z i j, Y.act.mat z i j = rho (Local p) m z (e i) (e j))
    (J : Fin n) (hd : 1 < d J) (hm : 0 < m J) :
    (Tag.outL (hbe:=hbe) hs he Y).obj ≠ (Tag.outR (hbe:=hbe) hs he Y).obj := by
  let a : Fin (d J) := ⟨0,by omega⟩
  let c : Fin (d J) := ⟨1,hd⟩
  have ac : a ≠ c := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  refine Tag.objects_ne hs he Y ⟨J,a,c⟩ (offdiag_counit (read_valid b hb) J a c ac) ?_
  intro h
  apply rho_offdiag (K:=Local p) J a c ⟨0,hm⟩
  ext i j
  rw [← e.apply_symm_apply i,← e.apply_symm_apply j,← hY,h]
  simp


end LeanK6.TraceBounds.Stage
