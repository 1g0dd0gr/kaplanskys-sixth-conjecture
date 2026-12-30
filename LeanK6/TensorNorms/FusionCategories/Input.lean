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
public import LeanK6.TensorNorms.FusionCategories.Words
public import LeanK6.TensorNorms.FusionCategories.DetLine
public import LeanK6.TensorNorms.SimpleObjects.Trace
public import LeanK6.TensorNorms.FusionNorms.General
public import LeanK6.TensorNorms.FusionNorms.Isometries

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

namespace LeanK6.Divisibility.General
open CategoryTheory MonoidalCategory Matrix Module
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Statements.Fusion
open scoped Kronecker

open CategoryTheory.Limits LeanK6.Ultra LeanK6.Orthogonal

attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
  [Fintype ι] [DecidableEq ι] {t : Table ι}
  {b : Basis ι (Local p) H} {hb : Fits b t}
  (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
  {S : Type} [Fintype S] {A : S → Letter.{0} t (read b)}
  (hA : Simple.Family A) [HasFiniteBiproducts (Center (RepCat (Local p) H))]
  (D : TwoSided (Center (RepCat (Local p) H))) {N : ℕ} (Q : Central b hb N)

local notation "K" => Local p
local notation "T" => simples b hb hs hA
local notation "C" => F (Local p) H
local notation "R" => realize b hb hs
local notation "J" => chart b hb hs hA D
local notation "𝓘" => present b hb hs hA D

def gapBound : ℝ := (ν p ((N : K)^2)).untop
  ((ν p).ne_top_iff.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Q.hN)))

def input : WordNorms T D C (gapBound Q) where
  r u v := Q.r (R u).2 (R v).2 ∘ coordinates (J u) (J v)
  norm u v := (Q.norm _ _).pullback (coordinates (J u) (J v)).toLinearMap
    (coordinates (J u) (J v)).injective
  sharp u v := by
    classical
    rw [gapBound,WithTop.coe_untop]
    let e := (Classical.choice (hA.split (R v).1)).perfect (Classical.choice (hA.split (R u).1)) hA
    have h : TraceMinimum (ν p) (Q.r (R u).2 (R v).2) (Q.r (R v).2 (R u).2)
        (fun f g => Matrix.trace (f.val * g.val)) (ν p ((N : K)^2)) :=
      trace_minimum_of_gap (Q.norm (R v).2 (R u).2) (local_balls p) (ν_surjective p)
        e (fun _ _ => rfl) (Q.gap _ _ e (fun _ _ => rfl))
    refine h.pullback (coordinates (J u) (J v)) (coordinates (J v) (J u)) ?_
    intro f g
    exact (trace_val C (J u) (J v) f g).trans (traceK_comm C g f)
  comp u v w f g := by
    refine (Q.comp (R u).2 (R v).2 (R w).2
      (coordinates (J v) (J w) g) (coordinates (J u) (J v) f)).trans_eq ?_
    exact congrArg (Q.r _ _) (Subtype.ext (val_comp (J u) (J v) (J w) f g).symm)
  tensor u v w z f g := by
    refine (Q.tensor (R u).2 (R v).2 (R w).2 (R z).2
      (coordinates (J u) (J v) f) (coordinates (J w) (J z) g)).trans_eq ?_
    exact congrArg (Q.r _ _) (Subtype.ext (val_tensor (J u) (J w) (J v) (J z) f g).symm)

theorem at_map (u v : Words t b) (a : (T).word D u ⟶ (T).word D v)
    {f : Matrix (R v).1.V (R u).1.V K} (e : val (J u) (J v) a = f)
    (h : Q.Support (R u).2 (R v).2 f) : 0 ≤ (input hs hA D Q).r u v a := by
  subst f
  exact h.val (val_maps (J u) (J v) a)

theorem integral (hD : D.Spherical C) (h : Q.Ribbon hs) :
    (input hs hA D Q).Integral where
  ident u := at_map hs hA D Q u u _ (val_id (J u)) (h.ident (R u).2)
  assoc u v w :=
    ⟨at_map hs hA D Q _ _ _ (val_assoc (J u) (J v) (J w))
      (h.assoc (R u).2 (R v).2 (R w).2).1,
     at_map hs hA D Q _ _ _ (val_assoc_inv (J u) (J v) (J w))
      (h.assoc (R u).2 (R v).2 (R w).2).2⟩
  left u :=
    ⟨at_map hs hA D Q _ _ _ (val_left (J u)) (h.lunit (R u).2).1,
     at_map hs hA D Q _ _ _ (val_left_inv (J u)) (h.lunit (R u).2).2⟩
  right u :=
    ⟨at_map hs hA D Q _ _ _ (val_right (J u)) (h.runit (R u).2).1,
     at_map hs hA D Q _ _ _ (val_right_inv (J u)) (h.runit (R u).2).2⟩
  braid u v :=
    ⟨at_map hs hA D Q _ _ _ (val_braid (J u) (J v)) (h.braid (R u).2 (R v).2),
     at_map hs hA D Q _ _ _ (val_inv _ _ _ (val_braid (J u) (J v))
       (inverse_right _ _ (read_reverse b hb hs))) (h.unbraid (R u).2 (R v).2)⟩
  ev u :=
    ⟨at_map hs hA D Q _ _ _ (D.val_ev hs (J u)) (h.capLeft (R u).2),
     at_map hs hA D Q _ _ _ (D.val_evR hs (J u) hD) (h.cap (R u).2)⟩
  coev u :=
    ⟨at_map hs hA D Q _ _ _ (D.val_coev hs (J u)) (h.cupLeft (R u).2),
     at_map hs hA D Q _ _ _ (D.val_coevR hs (J u) hD) (h.cup (R u).2)⟩
  minimum u := (input hs hA D Q).sum_minimum u
    (fun i => at_map hs hA D Q _ _ _ (val_ι (fun j => J (u j)) i)
      (h.inc (fun j => (R (u j)).2) i))
    (fun i => at_map hs hA D Q _ _ _ (val_π (fun j => J (u j)) i)
      (h.proj (fun j => (R (u j)).2) i))

end LeanK6.Divisibility.General
