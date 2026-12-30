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

public import LeanK6.Rigidity.Coinvariants.Permute

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

structure Degree (J : Type*) [Ring J] [HopfAlgebra ℂ J] (Y : Type) [AddCommGroup Y]
    [Module ℂ Y] where
  label : Label ℂ J
  into : label.X →ₗ[ℂ] Y

namespace Degree
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def prod (P : Degree J X) (Q : Degree J Y) : Degree J (X ⊗[ℂ] Y) :=
  ⟨tensor P.label Q.label,TensorProduct.map P.into Q.into⟩

abbrev Hom (P : Degree J X) := homUnit P.label.act

def read (P : Degree J X) (f : P.Hom) : X := P.into (f.val 1)

variable {P Q : Degree J X}

def identify (h : P = Q) : P.Hom ≃ₗ[ℂ] Q.Hom := by
  subst Q
  exact LinearEquiv.refl _ _

theorem identified (h : P = Q) (f : P.Hom) : Q.read (identify h f) = P.read f := by
  subst Q
  rfl

end Degree

def degree (b : ι → ℕ) (u : Module.Finite ℂ (part C T b))
    (v : ∀ (g : J) (x : DiskAlg C T), x ∈ part C T b → diskAct C T g x ∈ part C T b) :
    Degree J (DiskAlg C T) :=
  ⟨component C T b u v,(part C T b).subtype⟩

def slot (p : List ι) :=
  degree C T (tally p) (part_finite C T p) (stable C T p)

def product (m : ℕ) (i : (pieces C T m).index) : Degree J (pieces C T m).total :=
  ⟨factors C T m i,(many C T m i).into⟩

theorem slot_eq {p q : List ι} (e : tally p = tally q) : slot C T p = slot C T q := by
  have h (s t : ι → ℕ) (e : s = t) (u v w z) :
      degree C T s u v = degree C T t w z := by
    subst t
    rfl
  exact h _ _ e (part_finite C T p) (stable C T p) (part_finite C T q) (stable C T q)

theorem product_eq {m : ℕ} {i k : (pieces C T m).index}
    (e : contents C T m i = contents C T m k) : product C T m i = product C T m k := by
  induction m with
  | zero => exact slot_eq C T (p:=i) (q:=k) (congrFun e 0)
  | succ m ih =>
    rw [contents,contents] at e
    have h : tally (I:=ι) i.1 = tally k.1 := by simpa only [Fin.cons_zero] using congrFun e 0
    have w : contents C T m i.2 = contents C T m k.2 := funext fun j => by
      simpa only [Fin.cons_succ] using congrFun e j.succ
    change (slot C T i.1).prod (product C T m i.2) =
      (slot C T k.1).prod (product C T m k.2)
    rw [slot_eq C T h,ih w]

variable [Fintype ι]

def summand (b : ι → ℕ) : Degree J (DiskAlg C T) :=
  degree C T b (by rw [← read_listing b]; exact part_finite C T _)
    (by rw [← read_listing b]; exact stable C T _)

theorem slot_sum (p : List ι) : slot C T p = summand C T (tally p) := rfl

def graded : ∀ m, (Fin (m+1) → ι → ℕ) → Degree J (pieces C T m).total
  | 0, β => summand C T (β 0)
  | m+1, β => (summand C T (β 0)).prod (graded m (fun j => β j.succ))

theorem graded_eq (m : ℕ) (i : (pieces C T m).index) :
    graded C T m (contents C T m i) = product C T m i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [graded,contents,Fin.cons_zero]
    simp only [Fin.cons_succ,ih]
    rfl

omit [Fintype ι] in
theorem same_factors (m : ℕ) (i k : (pieces C T m).index)
    (e : contents C T m i = contents C T m k) : factors C T m i = factors C T m k :=
  congrArg Degree.label (product_eq C T e)

end LeanK6.Divisibility.Coinvariants
end
