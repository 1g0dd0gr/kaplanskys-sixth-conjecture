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

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Finite kernel of the simple-scalar gauge (§5.4)

Only the existence of a constituent in the tensor product of each pair of simples is
required. The number of simples gives a uniform torsion bound, independent of the
particular fusion multiplicities.
-/

noncomputable section
namespace LeanK6.IntegralTensors

variable {S K : Type*} [Fintype S] [Field K]

/-- The scalar attached to each constituent is the product of the
two scalars on the inputs. -/
def ScalarKernel (R : S → S → S → Prop) (z : S → Kˣ) : Prop :=
  ∀ a b c, R a b c → z c = z a * z b

namespace ScalarKernel
variable {R : S → S → S → Prop} {z : S → Kˣ}

omit [Fintype S] in
theorem power_occurs (h : ScalarKernel R z)
    (hR : ∀ a b, ∃ c, R a b c) (a : S) (n : ℕ) :
    ∃ b, z b = (z a)^(n+1) := by
  induction n with
  | zero => exact ⟨a, (pow_one _).symm⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := hR b a
    exact ⟨c,by rw [h _ _ _ hc,hb,←pow_succ]⟩

theorem bounded_order (h : ScalarKernel R z)
    (hR : ∀ a b, ∃ c, R a b c) (a : S) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧ (z a)^m = 1 := by
  choose b hb using h.power_occurs hR a
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card S + 1) => b i.val) (by simp)
  have haux (i j : Fin (Fintype.card S + 1)) (hlt : i.val < j.val)
      (heq : b i.val = b j.val) :
      ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card S ∧ (z a)^m = 1 := by
    refine ⟨j.val - i.val,by omega,by omega,?_⟩
    apply mul_right_cancel (b := (z a)^(i.val+1))
    rw [← pow_add, one_mul, show j.val - i.val + (i.val+1) = j.val+1 by omega,
      ← hb, ← hb, heq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt|hlt
  · exact haux i j hlt he
  exact haux j i hlt he.symm

theorem factorial (h : ScalarKernel R z)
    (hR : ∀ a b, ∃ c, R a b c) (a : S) :
    (z a) ^ (Fintype.card S).factorial = 1 := by
  obtain ⟨m,hm,hle,he⟩ := h.bounded_order hR a
  obtain ⟨n,hn⟩ := Nat.dvd_factorial hm hle
  rw [hn,pow_mul,he,one_pow]

theorem finite (R : S → S → S → Prop) (hR : ∀ a b, ∃ c, R a b c) :
    Finite {z : S → Kˣ // ScalarKernel R z} := by
  letI : NeZero (Fintype.card S).factorial := ⟨Nat.factorial_ne_zero _⟩
  let f : {z : S → Kˣ // ScalarKernel R z} → (S → rootsOfUnity (Fintype.card S).factorial K) :=
    fun z a => ⟨z.val a,(mem_rootsOfUnity _ _).mpr (z.property.factorial hR a)⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext a
  exact congrArg Subtype.val (congrFun h a)


/-- Entries of the scalar gauge on nonzero trivalent spaces. -/
def action (R : S → S → S → Prop) (z : S → Kˣ) : ∀ a b c, R a b c → Kˣ :=
  fun a b c _ => z a * z b / z c

omit [Fintype S] in
theorem ratio {y : S → Kˣ} (h : action R z = action R y) :
    ScalarKernel R (z / y) := by
  intro a b c hc
  have he : z a * z b / z c = y a * y b / y c :=
    congrFun (congrFun (congrFun (congrFun h a) b) c) hc
  rw [Pi.div_apply,Pi.div_apply,Pi.div_apply,div_mul_div_comm]
  rw [div_eq_div_iff_mul_eq_mul] at he ⊢
  rw [he,mul_comm]

theorem finite_fibre (R : S → S → S → Prop) (hR : ∀ a b, ∃ c, R a b c)
    (u : ∀ a b c, R a b c → Kˣ) :
    Finite {z : S → Kˣ // action R z = u} := by
  let A := {z : S → Kˣ // action R z = u}
  rcases isEmpty_or_nonempty A with hempty|h
  · infer_instance
  obtain ⟨y⟩ := h
  letI : Finite {z : S → Kˣ // ScalarKernel R z} := finite R hR
  let F : A → {z : S → Kˣ // ScalarKernel R z} :=
    fun x => ⟨x.val/y.val,ratio (x.property.trans y.property.symm)⟩
  apply Finite.of_injective F
  intro x x' he
  exact Subtype.ext (div_left_injective (b := y.val) (congrArg Subtype.val he))

end ScalarKernel
end LeanK6.IntegralTensors
