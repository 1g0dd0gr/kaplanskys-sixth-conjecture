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

public import LeanK6.ColoredSpheres.RibbonOperators.Loops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Concatenation of linear maps on tensor words -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids
variable {p q r s v w' : List I}

def mapJoin (f : U p ≃ₗ[k] U q) (g : U r ≃ₗ[k] U s) :
    U (p++r) ≃ₗ[k] U (q++s) :=
  ((joinOf C p r).symm.trans (TensorProduct.congr f g)).trans (joinOf C q s)

theorem mapJoin_tmul (f : U p ≃ₗ[k] U q) (g : U r ≃ₗ[k] U s) (x : U p) (y : U r) :
    mapJoin C f g (joinOf C p r (x ⊗ₜ[k] y)) = joinOf C q s ((f x) ⊗ₜ[k] g y) := by
  simp only [mapJoin,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]; rfl

theorem join_eq {V : Type*} [AddCommGroup V] [Module k V]
    {f g : U (p++r) ≃ₗ[k] V}
    (h : ∀ x y, f (joinOf C p r (x ⊗ₜ[k] y)) = g (joinOf C p r (x ⊗ₜ[k] y))) :
    f = g :=
  LinearEquiv.ext fun z => DFunLike.congr_fun (join_ext C p r f.toLinearMap g.toLinearMap h) z

theorem mapJoin_refl (p r : List I) :
    mapJoin C (LinearEquiv.refl k (U p)) (LinearEquiv.refl k (U r)) =
      LinearEquiv.refl k (U (p++r)) := by
  apply join_eq C (p:=p) (r:=r)
  intro x y; exact mapJoin_tmul C _ _ x y

theorem mapJoin_cat (f : U p ≃ₗ[k] U q) (g : U r ≃ₗ[k] U s)
    (f' : U q ≃ₗ[k] U v) (g' : U s ≃ₗ[k] U w') :
    mapJoin C (f.trans f') (g.trans g') = (mapJoin C f g).trans (mapJoin C f' g') := by
  apply join_eq C (p:=p) (r:=r)
  intro x y
  rw [LinearEquiv.trans_apply,mapJoin_tmul,mapJoin_tmul,mapJoin_tmul]
  rfl

theorem mapJoin_inv (f : U p ≃ₗ[k] U q) (g : U r ≃ₗ[k] U s) :
    mapJoin C f.symm g.symm = (mapJoin C f g).symm := by
  apply join_eq C (p:=q) (r:=s)
  intro x y
  apply (mapJoin C f g).injective
  rw [mapJoin_tmul,mapJoin_tmul,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem mapJoin_cons (i : I) (f : U p ≃ₗ[k] U q) (g : U r ≃ₗ[k] U s) :
    mapJoin C (inside C i f) g = inside C i (mapJoin C f g) := by
  apply join_eq C (p:=i::p) (r:=r)
  intro x y
  change (C i).X ⊗[k] U p at x
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [TensorProduct.add_tmul,map_add,hx,hz]
  | tmul x z =>
    rw [mapJoin_tmul,inside_apply,join_cons,join_cons]
    change _ = x ⊗ₜ[k] mapJoin C f g (joinOf C p r (z ⊗ₜ[k] y))
    rw [mapJoin_tmul]

theorem mapJoin_nil (g : U r ≃ₗ[k] U s) :
    mapJoin C (LinearEquiv.refl k (U [])) g = g := by
  apply join_eq C (p:=[]) (r:=r)
  intro x y
  rw [mapJoin_tmul,join_nil,join_nil,map_smul]; rfl

variable {C T}

theorem Walk.prefix (p : List I) {g : U r ≃ₗ[k] U s} (hg : Walk C T g) :
    Walk C T (mapJoin C (LinearEquiv.refl k (U p)) g) := by
  induction p with
  | nil => rwa [mapJoin_nil]
  | cons i p ih =>
    rw [← inside_refl C i p,mapJoin_cons]
    exact .push i ih

theorem Moves.prefix (p : List (Fin n)) {r s : List (Fin n)}
    {g : (word e r).X ≃ₗ[k] (word e s).X} (hg : Moves e T g) :
    Moves e T (mapJoin (letter e) (LinearEquiv.refl k (word e p).X) g) :=
  Walk.prefix p hg

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

