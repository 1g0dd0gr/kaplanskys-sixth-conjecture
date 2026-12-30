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

public import LeanK6.TensorNorms.WordNorms.Bend
public import LeanK6.Divisibility.TensorPowers.StabilizedOperations
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.OfFn
public import LeanK6.TensorNorms.WordNorms.Pair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Right-associated multilinear tensor powers of  intertwiners
-/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center LeanK6.Flag.TensorSlots
open scoped Kronecker

namespace Central.Powering
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {Q : Central b hb N}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}


def obj (b : Basis ι (Local p) H) (hb : Fits b t) (U : Letter.{0} t (read b)) :
    ℕ → Letter.{0} t (read b)
  | 0 => Letter.empty b hb (read_valid b hb)
  | k+1 => Letter.tensor b hb (read_valid b hb) U (obj b hb U k)

def label (u : Form b hb U) : ∀ k, Form b hb (obj b hb U k)
  | 0 => .unit
  | k+1 => u.tensor (label u k)

def headMap {X Y A B : Type} {V : Type} [AddCommGroup V] [Module (Local p) V]
    (g : V →ₗ[Local p] Matrix Y X (Local p)) {k : ℕ}
    (f : MultilinearMap (RingHom.id (Local p)) (fun _ : Fin k => V) (Matrix B A (Local p))) :
    V →ₗ[Local p] MultilinearMap (RingHom.id (Local p)) (fun _ : Fin k => V)
      (Matrix (Y × B) (X × A) (Local p)) where
  toFun x := (show Matrix B A (Local p) →ₗ[Local p] Matrix (Y × B) (X × A) (Local p) from
    { toFun := fun y => g x ⊗ₖ y
      map_add' := fun _ _ => Matrix.kronecker_add _ _ _
      map_smul' := fun _ _ => Matrix.kronecker_smul _ _ _ }).compMultilinearMap f
  map_add' x y := by
    apply MultilinearMap.ext
    intro a
    change g (x+y) ⊗ₖ f a = g x ⊗ₖ f a + g y ⊗ₖ f a
    rw [map_add,Matrix.add_kronecker]
  map_smul' c x := by
    apply MultilinearMap.ext
    intro a
    change g (c • x) ⊗ₖ f a = c • (g x ⊗ₖ f a)
    rw [map_smul,Matrix.smul_kronecker]

def tower (b : Basis ι (Local p) H) (hb : Fits b t) (U V : Letter.{0} t (read b)) :
    ∀ k : ℕ, MultilinearMap (RingHom.id (Local p)) (fun _ : Fin k => ↥(arrows U.R V.R))
      (Matrix (obj b hb V k).V (obj b hb U k).V (Local p))
  | 0 => MultilinearMap.constOfIsEmpty _ _ (1 : Matrix Unit Unit (Local p))
  | k+1 => LinearMap.uncurryLeft (M := fun _ : Fin (k+1) => ↥(arrows U.R V.R))
      (headMap (arrows U.R V.R).subtype (tower b hb U V k))

theorem tower_zero (a : Fin 0 → arrows U.R V.R) :
    tower b hb U V 0 a = (1 : Matrix Unit Unit (Local p)) := rfl

theorem tower_step {k : ℕ} (a : Fin (k+1) → arrows U.R V.R) :
    tower b hb U V (k+1) a = (a 0).val ⊗ₖ tower b hb U V k (Fin.tail a) := rfl

theorem tower_mem {k : ℕ} (a : Fin k → arrows U.R V.R) :
    tower b hb U V k a ∈ arrows (obj b hb U k).R (obj b hb V k).R := by
  induction k with
  | zero => exact arrows.ident _
  | succ k ih => exact arrows.tensor (read_valid b hb) (a 0).property (ih _)

def words (Q : Central b hb N) {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    {z : Slot (BlockIx d) → Local p} {G : Generators t (read b) (matrixTable d)}
    (γ : Block.Realizes.{0} G z) (u : Form b hb U) (v : Form b hb V) :
    Words (Local p) (arrows U.R V.R) where
  W k := Matrix (obj b hb V k).V (obj b hb U k).V (Local p)
  b k := Q.price γ (label u k) (label v k)
  word := tower b hb U V

theorem tower_comp (f : arrows U.R V.R) (g : arrows V.R W.R) (k : ℕ) :
    tower b hb V W k (fun _ => g) * tower b hb U V k (fun _ => f) =
      tower b hb U W k (fun _ => ⟨g.val*f.val,arrows.comp g.property f.property⟩) := by
  induction k with
  | zero => exact Matrix.one_mul (1 : Matrix Unit Unit (Local p))
  | succ k ih =>
    change (g.val ⊗ₖ tower b hb V W k (fun _ => g)) *
      (f.val ⊗ₖ tower b hb U V k (fun _ => f)) = (g.val*f.val) ⊗ₖ _
    rw [← Matrix.mul_kronecker_mul,ih]
    rfl

theorem tower_trace (f : arrows U.R V.R) (g : arrows V.R U.R) (k : ℕ) :
    Matrix.trace (tower b hb V U k (fun _ => g) * tower b hb U V k (fun _ => f)) =
      Matrix.trace (g.val*f.val)^k := by
  induction k with
  | zero =>
    change Matrix.trace ((1 : Matrix Unit Unit (Local p)) * 1) = _
    simp
  | succ k ih =>
    change Matrix.trace ((g.val ⊗ₖ tower b hb V U k (fun _ => g)) *
      (f.val ⊗ₖ tower b hb U V k (fun _ => f))) = _
    rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,ih,pow_succ']

end Central.Powering
end LeanK6.Power.Half.Double
