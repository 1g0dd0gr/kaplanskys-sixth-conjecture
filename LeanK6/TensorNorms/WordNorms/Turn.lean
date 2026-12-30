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

public import LeanK6.TensorNorms.WordNorms.Atlas
public import LeanK6.TensorNorms.WordNorms.Reg
public import LeanK6.Algebra.Double.Split

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Concrete changes of central coordinates and the trivalent gauge group -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open LeanK6.Flag.TensorSlots

section General
variable {K ι : Type} [Field K] [Fintype ι] {t : Table ι}
    {x : Slot ι → K} {U V W Z : Letter.{0} t x}

structure Turn (U : Letter.{0} t x) where
  val : Matrix U.V U.V K
  inv : Matrix U.V U.V K
  maps : val ∈ Maps U U
  maps_inv : inv ∈ Maps U U
  right : val * inv = 1
  left : inv * val = 1

namespace Turn

@[ext] theorem ext {A B : Turn U} (e : A.val = B.val) : A = B := by
  have h : A.inv = B.inv := by
    rw [← Matrix.mul_one A.inv,← B.right,← Matrix.mul_assoc,← e,A.left,Matrix.one_mul]
  cases A; cases B; cases e; cases h; rfl

instance : Group (Turn U) where
  one := ⟨1,1,Maps.ident _,Maps.ident _,Matrix.one_mul _,Matrix.one_mul _⟩
  mul a b := ⟨a.val*b.val,b.inv*a.inv,Maps.comp a.maps b.maps,Maps.comp b.maps_inv a.maps_inv,
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc b.val,b.right,Matrix.one_mul,a.right],
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc a.inv,a.left,Matrix.one_mul,b.left]⟩
  inv a := ⟨a.inv,a.val,a.maps_inv,a.maps,a.left,a.right⟩
  mul_assoc a b c := ext (Matrix.mul_assoc _ _ _)
  one_mul a := ext (Matrix.one_mul _)
  mul_one a := ext (Matrix.mul_one _)
  inv_mul_cancel a := ext a.left

@[simp] theorem one_val : (1 : Turn U).val = 1 := rfl
@[simp] theorem one_inv : (1 : Turn U).inv = 1 := rfl
@[simp] theorem inv_val (a : Turn U) : (a⁻¹).val = a.inv := rfl
@[simp] theorem inv_inv (a : Turn U) : (a⁻¹).inv = a.val := rfl
@[simp] theorem mul_val (a b : Turn U) : (a*b).val = a.val*b.val := rfl
@[simp] theorem mul_inv (a b : Turn U) : (a*b).inv = b.inv*a.inv := rfl

def send (A : Turn U) (B : Turn V) (f : Maps U V) : Maps U V :=
  ⟨_,Maps.comp (Maps.comp B.maps f.property) A.maps_inv⟩

theorem send_inv (A : Turn U) (B : Turn V) (f : Maps U V) :
    (A⁻¹).send B⁻¹ (A.send B f) = f := by
  apply Subtype.ext
  change B.inv * (B.val*f.val*A.inv) * A.val = f.val
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.left,Matrix.one_mul,
    Matrix.mul_assoc,A.left,Matrix.mul_one]

def carry (A : Turn U) (B : Turn V) : Maps U V ≃ₗ[K] Maps U V where
  toFun := A.send B
  invFun := (A⁻¹).send B⁻¹
  left_inv := A.send_inv B
  right_inv f := (A⁻¹).send_inv B⁻¹ f
  map_add' f g := Subtype.ext (by simp only [send,Submodule.coe_add,Matrix.mul_add,Matrix.add_mul])
  map_smul' c f := Subtype.ext (by simp only [send,Submodule.coe_smul, Matrix.mul_smul,Matrix.smul_mul]; rfl)

theorem carry_val (A : Turn U) (B : Turn V) (f : Maps U V) :
    (A.carry B f).val = B.val * f.val * A.inv := rfl

theorem carry_mul (A C : Turn U) (B D : Turn V) (f : Maps U V) :
    (A*C).carry (B*D) f = A.carry B (C.carry D f) := by
  apply Subtype.ext
  simp only [carry_val,mul_val,mul_inv,Matrix.mul_assoc]

@[simp] theorem carry_one (f : Maps U V) : (1 : Turn U).carry (1 : Turn V) f = f := by
  apply Subtype.ext
  simp only [carry_val,one_val,one_inv,Matrix.one_mul,Matrix.mul_one]

end Turn
end General

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι K H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {U V W Z : Letter.{0} t (read b)}

structure Scheme (hb : Fits b t)
    {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → K}
    {G : Generators t (read b) (matrixTable d)} (γ : Block.Realizes.{0} G z)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) where
  unit : Turn (Letter.empty b hb (read_valid b hb))
  single : ∀ i, Turn (State.contra b hb hs (γ.simpF i))
  binary : ∀ i j, Turn (Letter.tensor b hb (read_valid b hb) (γ.simpF i) (γ.simpF j))

namespace Scheme
variable {n : ℕ} {d : Fin n → ℕ} {z : Slot (BlockIx d) → K}
    {G : Generators t (read b) (matrixTable d)} {γ : Block.Realizes.{0} G z}

@[ext] theorem ext {A B : Scheme hb γ hs} (hu : A.unit = B.unit)
    (hs' : ∀ i, A.single i = B.single i) (ht : ∀ i j, A.binary i j = B.binary i j) :
    A = B := by
  cases A; cases B; congr
  · exact funext hs'
  · exact funext fun i => funext (ht i)

instance : Group (Scheme hb γ hs) where
  one := ⟨1,fun _ => 1,fun _ _ => 1⟩
  mul a b := ⟨a.unit*b.unit,fun i => a.single i*b.single i,fun i j => a.binary i j*b.binary i j⟩
  inv a := ⟨a.unit⁻¹,fun i => (a.single i)⁻¹,fun i j => (a.binary i j)⁻¹⟩
  mul_assoc a b c := ext (mul_assoc _ _ _) (fun _ => mul_assoc _ _ _) (fun _ _ => mul_assoc _ _ _)
  one_mul a := ext (one_mul _) (fun _ => one_mul _) (fun _ _ => one_mul _)
  mul_one a := ext (mul_one _) (fun _ => mul_one _) (fun _ _ => mul_one _)
  inv_mul_cancel a := ext (inv_mul_cancel _) (fun _ => inv_mul_cancel _) (fun _ _ => inv_mul_cancel _)

end Scheme
end LeanK6.Power.Half.Double
