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

public import LeanK6.ColoredSpheres.BarComplex.Orbit
public import Mathlib.Data.List.FinRange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 5600

/-! §3.2. A common exchange on two rows gives place permutations on
column labels. All words of a given length are considered at once. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Orbit
open LinearMap Submodule

variable {k I D B A : Type*} [Field k] [Ring B] [Algebra k B] (x : I → D → B)

def Exchanges (k : Type*) [Field k] [Algebra k B] (x : I → D → B) : Prop :=
  ∀ a b : D, (fun z : I × I => x z.1 a * x z.2 b) ∈
    span k (Set.range fun p : D × D => fun z : I × I => x z.2 p.1 * x z.1 p.2)

def listed (l : List A) (a : Fin l.length → D) (w : A → I) : B :=
  word x (w ∘ l.get) a

theorem listed_cons (t : A) (l : List A)
    (a : Fin (t :: l).length → D) (w : A → I) :
    listed x (t :: l) a w = x (w t) (a 0) * listed x l (Fin.tail a) w := by
  unfold listed
  rw [word_succ]
  rfl

private theorem apply_span {E F J : Type*}
    [AddCommGroup E] [AddCommGroup F] [Module k E] [Module k F]
    (M : Submodule k F) (p : E →ₗ[k] F) (y : J → E)
    (hy : ∀ j, p (y j) ∈ M) {v : E} (hv : v ∈ span k (Set.range y)) : p v ∈ M := by
  have h : span k (Set.range y) ≤ M.comap p := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hy j
  exact h hv

theorem listed_perm (h : Exchanges k x) {l l' : List A} (e : l.Perm l') :
    span k (Set.range (listed x l)) ≤ span k (Set.range (listed x l')) := by
  induction e with
  | nil => exact le_rfl
  | @cons t l r _ ih =>
    apply span_le.mpr
    rintro _ ⟨a, rfl⟩
    let P : ((A → I) → B) →ₗ[k] ((A → I) → B) := LinearMap.pi fun w =>
      (LinearMap.mulLeft k (x (w t) (a 0))).comp (proj w)
    have eq : listed x (t :: l) a = P (listed x l (Fin.tail a)) :=
      funext fun w => listed_cons x t l a w
    rw [eq]
    refine apply_span _ P (listed x r) ?_ (ih (subset_span (Set.mem_range_self _)))
    intro b
    apply subset_span
    refine ⟨Fin.cons (α:=fun _ => D) (a 0) b, ?_⟩
    ext w
    rw [listed_cons, Fin.cons_zero, Fin.tail_cons]
    rfl
  | swap t u l =>
    apply span_le.mpr
    rintro _ ⟨a, rfl⟩
    let V := listed x l (Fin.tail (Fin.tail a))
    let P : (I × I → B) →ₗ[k] ((A → I) → B) := LinearMap.pi fun w =>
      (LinearMap.mulRight k (V w)).comp (proj (w u, w t))
    have eq : listed x (u :: t :: l) a =
        P (fun z => x z.1 (a 0) * x z.2 (Fin.tail a 0)) := by
      ext w
      rw [listed_cons, listed_cons, ← mul_assoc]
      rfl
    rw [eq]
    refine apply_span _ P _ ?_ (h (a 0) (Fin.tail a 0))
    intro b
    apply subset_span
    refine ⟨Fin.cons (α:=fun _ => D) b.1
      (Fin.cons (α:=fun _ => D) b.2 (Fin.tail (Fin.tail a))), ?_⟩
    ext w
    rw [listed_cons, listed_cons, Fin.cons_zero, Fin.tail_cons, Fin.cons_zero,
      Fin.tail_cons, ← mul_assoc]
    rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem listed_ofFn {m : ℕ} (z : Fin m → A) :
    Set.range (listed x (List.ofFn z)) =
      Set.range (fun a : Fin m → D => fun w : A → I => word x (w ∘ z) a) := by
  have reindex {n : ℕ} (h : n = m) :
      Set.range (fun a : Fin n → D => fun w : A → I => word x (w ∘ (z ∘ Fin.cast h)) a) =
      Set.range (fun a : Fin m → D => fun w : A → I => word x (w ∘ z) a) := by
    subst n
    rfl
  have hz : (List.ofFn z).get = z ∘ Fin.cast (show (List.ofFn z).length = m from List.length_ofFn) := by
    ext i
    simp <;> rfl
  unfold listed
  rw [hz]
  exact reindex _

def wordRows (k : Type*) [Field k] [Algebra k B] (x : I → D → B) (m : ℕ) :
    Submodule k ((Fin m → I) → B) :=
  span k (Set.range (fun a : Fin m → D => fun w : Fin m → I => word x w a))

theorem wordRows_perm (h : Exchanges k x) {m : ℕ} (σ : Equiv.Perm (Fin m))
    (a : Fin m → D) :
    (fun w : Fin m → I => word x (w ∘ σ) a) ∈ wordRows k x m := by
  have e := listed_perm x h (σ.ofFn_comp_perm (_root_.id : Fin m → Fin m))
  rw [listed_ofFn, listed_ofFn] at e
  exact e (subset_span ⟨a, rfl⟩)

end LeanK6.ColoredSpheres.Orbit
end
