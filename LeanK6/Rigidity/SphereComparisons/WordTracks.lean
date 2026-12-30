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

public import LeanK6.Rigidity.SphereComparisons.WordTensor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral

namespace LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange

open DiskBraids
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 5300
set_option linter.unusedSectionVars false

variable {k K J J' : Type*} [Field k] [Field K] [Ring J] [Ring J']
  [HopfAlgebra k J] [HopfAlgebra K J']
  {n : ℕ} {d : Fin n → ℕ}
  {σ : k →+* K} {e : J ≃ₐ[k] SplitAlg k d} {e' : J' ≃ₐ[K] SplitAlg K d}
  {T : Crossing k J} {T' : Crossing K J'}
  (D : WordChange σ e e' T T')

local notation "transfer" => wordLift σ e e'

/-- Evaluate an R tensor on the first two positions, then flip. -/
def crossingEval {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]
    {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d) (i j : Fin n)
    (p : List (Fin n)) (x : Fin (d i) → k) (y : Fin (d j) → k) (z : (word e p).X) :
    J ⊗[k] J →ₗ[k] (word e (j::i::p)).X :=
  (TensorProduct.map (acts (simple e j) y)
    (((TensorProduct.mk k (Fin (d i) → k) (word e p).X).flip z).comp
      (acts (simple e i) x))).comp (TensorProduct.comm k J J).toLinearMap

theorem crossingEval_tmul (i j : Fin n) (p : List (Fin n)) (x : Fin (d i) → k)
    (y : Fin (d j) → k) (z : (word e p).X) (l r : J) :
    crossingEval e i j p x y z (l ⊗ₜ[k] r) =
      simple e j r y ⊗ₜ[k] (simple e i l x ⊗ₜ[k] z) := rfl

theorem front_raw (i j : Fin n) (p : List (Fin n)) (x : Fin (d i) → k)
    (y : Fin (d j) → k) (z : (word e p).X) :
    front (letter e) T i j p (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = crossingEval e i j p x y z T.raw := by
  rw [front_apply,Crossing.raw,map_sum]
  simp only [crossingEval_tmul]
  rfl

theorem crossing_map (i j : Fin n) (p : List (Fin n)) (x : Fin (d i) → k)
    (y : Fin (d j) → k) (z : (word e p).X) (v : J ⊗[k] J) :
    transfer (j::i::p) (crossingEval e i j p x y z v) =
      crossingEval e' i j p (point σ i x) (point σ j y) (transfer p z)
        (TensorProduct.map D.f D.f v) := by
  induction v using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u v =>
    rw [TensorProduct.map_tmul,crossingEval_tmul,crossingEval_tmul,
      transfer_tmul (σ:=σ) (e:=e) (e':=e'),transfer_tmul (σ:=σ) (e:=e) (e':=e'),
      D.letter_action,D.letter_action]

include D in
theorem front_map (i j : Fin n) (p : List (Fin n)) (z : (word e (i::j::p)).X) :
    transfer (j::i::p) (front (letter e) T i j p z) =
      front (letter e') T' i j p (transfer (i::j::p) z) := by
  change (Fin (d i) → k) ⊗[k] (word e (j::p)).X at z
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add,hz,hw]
  | tmul a b =>
    change (Fin (d j) → k) ⊗[k] (word e p).X at b
    induction b using TensorProduct.inductionOn with
    | add b c hb hc => simp only [TensorProduct.tmul_add,map_add,hb,hc]
    | tmul b c =>
      change transfer (j::i::p) (front (letter e) T i j p (a ⊗ₜ[k] (b ⊗ₜ[k] c))) =
        front (letter e') T' i j p (point σ i a ⊗ₜ[K] (point σ j b ⊗ₜ[K] transfer p c))
      rw [front_raw,front_raw,D.crossing_map,D.cross]

theorem inside_map (i : Fin n) {p q : List (Fin n)}
    (f : (word e p).X ≃ₗ[k] (word e q).X)
    (g : (word e' p).X ≃ₗ[K] (word e' q).X)
    (comm : ∀ x, transfer q (f x) = g (transfer p x)) (x : (word e (i::p)).X) :
    transfer (i::q) (inside (letter e) i f x) =
      inside (letter e') i g (transfer (i::p) x) := by
  change (Fin (d i) → k) ⊗[k] (word e p).X at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    change transfer (i::q) (x ⊗ₜ[k] f y) = point σ i x ⊗ₜ[K] g (transfer p y)
    rw [transfer_tmul (σ:=σ) (e:=e) (e':=e'),comm]

include D in
theorem edge_map (i : ℕ) (p : List (Fin n)) (x : (word e p).X) :
    transfer (exchange i p) (edge (letter e) T i p x) =
      edge (letter e') T' i p (transfer p x) := by
  induction i generalizing p with
  | zero =>
    match p with
    | [] => rfl
    | [_] => rfl
    | a::b::p => exact D.front_map a b p x
  | succ i ih =>
    cases p with
    | nil => rfl
    | cons a p => exact inside_map a _ _ (ih p) x

def bundleLift (σ : k →+* K) (e : J ≃ₐ[k] SplitAlg k d) (e' : J' ≃ₐ[K] SplitAlg K d)
    (z : Bundle (letter e)) : Bundle (letter e') :=
  cell (letter e') z.1 (wordLift σ e e' z.1 z.2)

include D in
theorem braid_map {m : ℕ} (g : Disk m) (z : Bundle (letter e)) :
    bundleLift σ e e' (braidOf (letter e) T m g z) =
      braidOf (letter e') T' m g (bundleLift σ e e' z) := by
  induction g using disk_induction generalizing z with
  | one => rw [map_one,map_one]; rfl
  | atom i =>
    rcases z with ⟨p,z⟩
    rw [braid_gen,braid_gen]
    change bundleLift σ e e' (tag (letter e) T m i (cell _ p z)) =
      tag (letter e') T' m i (cell _ p (transfer p z))
    by_cases h : p.length = m
    · rw [tag_yes _ _ _ _ h,tag_yes _ _ _ _ h]
      exact congrArg (cell (letter e') (exchange i p)) (D.edge_map i p z)
    · rw [tag_no _ _ _ _ h,tag_no _ _ _ _ h]
      rfl
  | mul g h ih hg => rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,hg]
  | inv g ih =>
    rw [map_inv,map_inv]
    apply (braidOf (letter e') T' m g).injective
    rw [←ih,perm_apply_inverse,perm_apply_inverse]

include D in
theorem loop_map (p : List (Fin n)) (g : colored p) (x : (word e p).X) :
    transfer p ((liftLoop (letter e) T g).val x) =
      (liftLoop (letter e') T' g).val (transfer p x) := by
  have h := D.braid_map g.val (cell (letter e) p x)
  rw [liftLoop_track (letter e) T g x] at h
  change cell (letter e') p (transfer p ((liftLoop (letter e) T g).val x)) =
    braidOf (letter e') T' p.length g.val (cell (letter e') p (transfer p x)) at h
  rw [liftLoop_track (letter e') T' g _] at h
  exact cell_inj (letter e') h

end LeanK6.ColoredSpheres.Braid.RibbonOperators.WordChange
end
