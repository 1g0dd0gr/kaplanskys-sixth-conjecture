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

public import LeanK6.ColoredSpheres.RibbonOperators.Word

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Coherent concatenation of ordinary tensor words -/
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

def inside (i : I) {p q : List I} (f : U p ≃ₗ[k] U q) :
    U (i::p) ≃ₗ[k] U (i::q) :=
  f.lTensor (C i).X

theorem inside_apply (i : I) {p q : List I} (f : U p ≃ₗ[k] U q) (x : (C i).X) (y : U p) :
    inside C i f (x ⊗ₜ[k] y) = x ⊗ₜ[k] f y := rfl

theorem inside_equiv (i : I) {p q : List I} (f : U p ≃ₗ[k] U q)
    (h : Equivariant (A p) (A q) f.toLinearMap) :
    Equivariant (A (i::p)) (A (i::q)) (inside C i f).toLinearMap :=
  lift_right _ _ (C i).act f.toLinearMap h

def joinOf : ∀ p q : List I, U p ⊗[k] U q ≃ₗ[k] U (p++q)
  | [], q => TensorProduct.lid k (U q)
  | i::p, q => (TensorProduct.assoc k (C i).X (U p) (U q)).trans ((joinOf p q).lTensor (C i).X)

abbrev join (p q : List (Fin n)) := joinOf (letter e) p q

theorem join_nil (q : List I) (z : k) (y : U q) :
    joinOf C [] q (z ⊗ₜ[k] y) = z • y := rfl

theorem join_cons (i : I) (p q : List I) (u : (C i).X) (x : U p) (y : U q) :
    joinOf C (i::p) q ((u ⊗ₜ[k] x) ⊗ₜ[k] y) =
      u ⊗ₜ[k] joinOf C p q (x ⊗ₜ[k] y) := rfl

theorem join_equiv (p q : List I) :
    Equivariant (pair (A p) (A q)) (A (p++q)) (joinOf C p q).toLinearMap := by
  induction p with
  | nil => exact equiv_lid (A q)
  | cons i p ih =>
    let α := TensorProduct.assoc k (C i).X (U p) (U q)
    let f := (joinOf C p q).toLinearMap.lTensor (C i).X
    have hf := lift_right _ _ (C i).act _ ih
    intro g z
    exact (congrArg f (reassoc (C i).act (A p) (A q) g z)).trans (hf g (α z))

def changeOf {p q : List I} (h : p = q) : U p ≃ₗ[k] U q := h ▸ LinearEquiv.refl k (U p)

theorem change_refl (p : List I) (x : U p) : changeOf C (rfl : p = p) x = x := rfl

theorem change_eq {p q : List I} (h : p = q) :
    Equivariant (A p) (A q) (changeOf C h).toLinearMap := by subst q; intro g x; rfl

theorem change_cons (i : I) {p q : List I} (h : p = q) (x : (C i).X) (y : U p) :
    changeOf C (congrArg (i :: ·) h) (x ⊗ₜ[k] y) = x ⊗ₜ[k] changeOf C h y := by subst q; rfl

theorem join_assoc (p q r : List I) (x : U p) (y : U q) (z : U r) :
    changeOf C (List.append_assoc p q r)
      (joinOf C (p++q) r ((joinOf C p q (x ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
      joinOf C p (q++r) (x ⊗ₜ[k] joinOf C q r (y ⊗ₜ[k] z)) := by
  induction p with
  | nil =>
    change k at x
    change joinOf C q r (((x : k) • y) ⊗ₜ[k] z) = (x : k) • _
    rw [← TensorProduct.smul_tmul',map_smul]
  | cons i p ih =>
    change (C i).X ⊗[k] U p at x
    induction x using TensorProduct.inductionOn with
    | add x w hx hw => simp only [TensorProduct.add_tmul,map_add,hx,hw]
    | tmul x w =>
      change changeOf C (congrArg (i :: ·) (List.append_assoc p q r))
        (x ⊗ₜ[k] joinOf C (p++q) r ((joinOf C p q (w ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
        x ⊗ₜ[k] joinOf C p (q++r) (w ⊗ₜ[k] joinOf C q r (y ⊗ₜ[k] z))
      rw [change_cons C i (List.append_assoc p q r),ih]

theorem join_ext {V : Type*} [AddCommGroup V] [Module k V] (p q : List I)
    (f g : U (p++q) →ₗ[k] V)
    (h : ∀ x y, f (joinOf C p q (x ⊗ₜ[k] y)) = g (joinOf C p q (x ⊗ₜ[k] y))) :
    f = g := by
  have h0 : f.comp (joinOf C p q).toLinearMap = g.comp (joinOf C p q).toLinearMap := by
    ext x y; exact h x y
  ext z
  obtain ⟨w,rfl⟩ := (joinOf C p q).surjective z
  exact DFunLike.congr_fun h0 w

end RibbonOperators
end LeanK6.ColoredSpheres.Braid
