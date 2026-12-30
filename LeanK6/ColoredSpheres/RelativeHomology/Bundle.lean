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

public import LeanK6.ColoredSpheres.RelativeHomology.FamilyAction
public import LeanK6.ColoredSpheres.RelativeHomology.Augment
public import LeanK6.ColoredSpheres.RelativeHomology.Selectors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! Each summand of the presentation on any number of disk blocks is
homogeneous of precisely the concatenated degree. Removing unit slots
kills exactly the summands with an empty block. -/
noncomputable section
open Module TensorProduct
namespace LeanK6.PeriodMaps.Family
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 3500
universe u v w
variable {k : Type u} [Field k]
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
variable {J : Type v} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "V₀" => fun p => Label.X (wordOf C p)
local notation "B" => DiskAlg C T
open FourFaces Selection Unpack
local notation "Pₘ" => pieces C T
local notation "F₊" => nonemptyPart C T

theorem Descends.span {P : Pieces k} (h : Descends.{u,u} P) (D : Submodule k P.total)
    (hq : ∀ i x, P.q i x ∈ D) : D = ⊤ := by
  have he : D.mkQ = 0 := by
    apply h.ext P
    intro i x
    exact (Submodule.Quotient.mk_eq_zero D).mpr (hq i x)
  apply eq_top_iff.mpr
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero D).mp
  exact LinearMap.congr_fun he x

def rows : ∀ m : ℕ, (Pₘ m).index → List I
  | 0, i => i
  | m+1, i => (show List I from i.1) ++ rows m i.2

def alive : ∀ m : ℕ, (Pₘ m).index → Prop
  | 0, i => i ≠ []
  | m+1, i => i.1 ≠ [] ∧ alive m i.2

def hits (m : ℕ) (α : I → ℕ) (i : (Pₘ m).index) : Prop :=
  alive C T m i ∧ tally (rows C T m i) = α

def allSlots (f : Module.End k B) : ∀ m : ℕ, Module.End k (Pₘ m).total
  | 0 => f
  | m+1 => TensorProduct.map f (allSlots f m)

theorem allSlots_on (c : List I → k) (f : Module.End k B)
    (he : ∀ p x, f (single C T p x) = c p • single C T p x)
    (w : ∀ m, (Pₘ m).index → k) (h₀ : ∀ i, w 0 i = c i)
    (h₁ : ∀ m i j, w (m+1) (i,j) = c i * w m j)
    (m : ℕ) (i : (Pₘ m).index) (y : (Pₘ m).leaf i) :
    allSlots C T f m ((Pₘ m).q i y) = w m i • (Pₘ m).q i y := by
  induction m with
  | zero => rw [h₀]; exact he i y
  | succ m ih =>
    rcases i with ⟨p,i⟩
    change V₀ p ⊗[k] (Pₘ m).leaf i at y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]
    | tmul x y =>
      change TensorProduct.map f (allSlots C T f m)
        (TensorProduct.map (single C T p) ((Pₘ m).q i) (x ⊗ₜ[k] y)) =
        w (m+1) (p,i) • TensorProduct.map (single C T p) ((Pₘ m).q i) (x ⊗ₜ[k] y)
      rw [TensorProduct.map_tmul,TensorProduct.map_tmul,he,ih,smul_tmul_smul,h₁]

variable [Fintype I]
open Classical in
theorem cut_on (m : ℕ) (i : (Pₘ m).index) (y : (Pₘ m).leaf i) :
    allSlots C T F₊ m ((Pₘ m).q i y) = if alive C T m i then (Pₘ m).q i y else 0 := by
  let w : ∀ m, (Pₘ m).index → k := fun m i => if alive C T m i then 1 else 0
  have he (p : List I) (x : V₀ p) : F₊ (single C T p x) = w 0 p • single C T p x := by
    by_cases hp : p = []
    · subst p
      change k at x
      rw [single_empty,Algebra.algebraMap_eq_smul_one,map_smul,nonemptyPart_one]
      simp [w,alive]
    · rw [nonemptyPart_single C T hp]
      simp [w,alive,hp]
  have hw (n : ℕ) (p : List I) (j : (Pₘ n).index) :
      w (n+1) (p,j) = w 0 p * w n j := by
    by_cases hp : p = [] <;> simp [w,alive,hp]
  rw [allSlots_on C T (w 0) F₊ he w (fun _ => rfl) hw]
  by_cases ha : alive C T m i <;> simp [w,ha]

def colorsAt (m : ℕ) (t : I → k) : Module.End k (Pₘ m).total :=
  allSlots C T (scale C T t).toLinearMap m

theorem color_on (m : ℕ) (i : (Pₘ m).index) (y : (Pₘ m).leaf i) :
    (Pₘ m).q i y ∈ fiber (colorsAt C T m) (tally (rows C T m i)) := by
  intro t
  exact allSlots_on C T (fun p => RibbonOperators.weight t (tally p)) (scale C T t).toLinearMap
    (scale_single C T t) (fun n j => RibbonOperators.weight t (tally (rows C T n j)))
    (fun _ => rfl) (fun _ p j => weight_append t p _) m i y

end LeanK6.PeriodMaps.Family

