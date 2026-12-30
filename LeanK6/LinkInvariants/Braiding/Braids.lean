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

public import LeanK6.LinkInvariants.Braiding.Partial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

namespace LeanK6.Divisibility.Braiding
open CategoryTheory LeanK6.Statements.Links
variable {C : Type}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c d u v w x y z : Row C}

def Up (x : Row C) := ∀ i ∈ cells x, i.2 = true

theorem cells_mul (x y : Row C) : cells (x*y) = cells x ++ cells y := x.app (cells y)

@[simp] theorem up_nil : Up (1 : Row C) := by
  intro i h
  exact False.elim (List.not_mem_nil h)

@[simp] theorem up_pos (t : C) : Up (pos t) := by
  intro i h
  have e : i = (t,true) := List.mem_singleton.mp h
  rw [e]

@[simp] theorem up_mul {x y : Row C} : Up (x*y) ↔ Up x ∧ Up y := by
  simp only [Up,cells_mul,List.mem_append,or_imp,forall_and]

theorem Up.join (hx : Up x) (hy : Up y) : Up (x*y) := up_mul.mpr ⟨hx,hy⟩

inductive Braid : ∀ {x y : Row C}, (x ⟶ y) → Prop
  | wire {x : Row C} (h : Up x) : Braid (𝟙 x)
  | cross (s : Bool) {x y : Row C} (hx : Up x) (hy : Up y) : Braid (cross s x y)
  | thenDo {x y z : Row C} {f : x ⟶ y} {g : y ⟶ z} :
      Braid f → Braid g → Braid (f ≫ g)
  | pair {x y z w : Row C} {f : x ⟶ y} {g : z ⟶ w} :
      Braid f → Braid g → Braid (f ⊚ g)

theorem Braid.up {f : a ⟶ b} (hf : Braid f) : Up a ∧ Up b := by
  induction hf with
  | wire h => exact ⟨h,h⟩
  | cross _ h k => exact ⟨h.join k,k.join h⟩
  | thenDo _ _ ih ik => exact ⟨ih.1,ik.2⟩
  | pair _ _ ih ik => exact ⟨ih.1.join ik.1,ih.2.join ik.2⟩

inductive Traced : ∀ {x y : Row C}, (x ⟶ y) → Prop
  | braid {x y : Row C} {f : x ⟶ y} : Braid f → Traced f
  | close {x y : Row C} (t : C) {f : x*pos t ⟶ y*pos t} : Traced f → Traced (traceR t f)

namespace Traced
variable {f : a ⟶ b} {g : b ⟶ c}

theorem up (hf : Traced f) : Up a ∧ Up b := by
  induction hf with
  | braid h => exact h.up
  | close _ _ ih => exact ⟨(up_mul.mp ih.1).1,(up_mul.mp ih.2).1⟩

theorem pre (hf : Braid f) (hg : Traced g) : Traced (f ≫ g) := by
  induction hg generalizing a with
  | braid h => exact .braid (hf.thenDo h)
  | close t _ ih =>
    rw [trace_before]
    exact .close t (ih (hf.pair (.wire (up_pos t))))

theorem post (hf : Traced f) (hg : Braid g) : Traced (f ≫ g) := by
  induction hf generalizing c with
  | braid h => exact .braid (h.thenDo hg)
  | close t _ ih =>
    rw [trace_after]
    exact .close t (ih (hg.pair (.wire (up_pos t))))

theorem front (hf : Traced f) (hx : Up x) : Traced (𝟙 x ⊚ f) := by
  induction hf with
  | braid h => exact .braid ((Braid.wire hx).pair h)
  | close t _ ih =>
    rw [trace_pad]
    exact .close t ih

theorem back (hf : Traced f) (hx : Up x) : Traced (f ⊚ 𝟙 x) := by
  have h := (pre (Braid.cross true hf.up.1 hx) (hf.front hx)).post
    (Braid.cross false hx hf.up.2)
  erw [Category.assoc,natural,← Category.assoc,cancel true,Category.id_comp] at h
  exact h

theorem thenDo (hf : Traced f) (hg : Traced g) : Traced (f ≫ g) := by
  induction hg generalizing a with
  | braid h => exact hf.post h
  | close t _ ih =>
    rw [trace_before]
    exact .close t (ih (hf.back (up_pos t)))

theorem pair {g : c ⟶ d} (hf : Traced f) (hg : Traced g) : Traced (f ⊚ g) := by
  rw [← parallel_lr]
  exact (hf.back hg.up.1).thenDo (hg.front hf.up.2)

theorem curl (s : Bool) (t : C) : Traced (twist s t) :=
  .close t (.braid (.cross s (up_pos t) (up_pos t)))

end Traced

end LeanK6.Divisibility.Braiding
end
