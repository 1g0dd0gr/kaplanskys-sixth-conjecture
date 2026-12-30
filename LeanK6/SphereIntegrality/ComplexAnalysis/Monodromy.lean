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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Branches
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module Complex
open scoped Classical Real
namespace ComplexAnalysis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {r : ℝ}
    {ι : Type} {S : ℂ → Finset V} {g : ι → ℂ → V}

def preDisc (r : ℝ) := {z : ℂ | ‖exp z‖ < r}

def turn : ℂ := 2 * π * I

theorem preDisc.openSet (r : ℝ) : IsOpen (preDisc r) :=
  isOpen_lt continuous_exp.norm continuous_const

theorem preDisc.convex (a : 0 < r) : Convex ℝ (preDisc r) := by
  simpa only [preDisc,norm_exp,Real.lt_log_iff_exp_lt a] using
    convex_halfSpace_lt (show IsLinearMap ℝ Complex.re from reCLM.toLinearMap.isLinear) (Real.log r)

theorem preDisc.nonempty (a : 0 < r) : (preDisc r).Nonempty := by
  refine ⟨↑(Real.log r - 1),?_⟩
  simp only [preDisc,mem_ofPred_eq,norm_exp,ofReal_re,← Real.lt_log_iff_exp_lt a]
  exact sub_lt_self _ one_pos

theorem preDisc.shift {z : ℂ} (a : z ∈ preDisc r) : z+turn ∈ preDisc r := by
  change ‖exp (z+turn)‖ < r
  rw [show exp (z+turn) = exp z from exp_periodic z]
  exact a

theorem preDisc.int_shift {z : ℂ} (a : z ∈ preDisc r) (n : ℤ) :
    z + (n:ℂ) * turn ∈ preDisc r := by
  change ‖exp (z + (n:ℂ) * turn)‖ < r
  rw [exp_add,turn,exp_int_mul_two_pi_mul_I,mul_one]
  exact a

theorem turn_perm [Finite ι] (a : 0 < r)
    (h : ∀ z ∈ preDisc r, Branches (S ∘ exp) z)
    (l : Labelling (S ∘ exp) (preDisc r) ι g) :
    ∃ p : Equiv.Perm ι, ∀ i, ∀ z ∈ preDisc r, g i (z+turn) = g (p i) z := by
  obtain ⟨w,m⟩ := preDisc.nonempty a
  have b (i) (z : ℂ) (u : z ∈ preDisc r) : g i (z+turn) ∈ (S ∘ exp) z := by
    have k := l.has i (preDisc.shift u)
    rw [Function.comp_apply,show exp (z+turn) = exp z from exp_periodic z] at k
    exact k
  choose p e using fun i => (l.mem w m _).mp (b i w m)
  have t : Function.Injective p := fun i j d => l.inj _ (preDisc.shift m)
    ((e i).symm.trans (d ▸ e j))
  refine ⟨Equiv.ofBijective p ⟨t,Finite.injective_iff_surjective.mp t⟩,?_⟩
  intro i z k
  exact Branches.eqOn h (preDisc.convex a).isPreconnected
    ((l.cont i).comp (f := fun y => y+turn) (by fun_prop) (fun _ r => preDisc.shift r))
    (l.cont (p i)) (b i) (fun _ q => l.has _ q) m (e i).symm k

theorem turns [Finite ι] (a : 0 < r)
    (h : ∀ z ∈ preDisc r, Branches (S ∘ exp) z)
    (l : Labelling (S ∘ exp) (preDisc r) ι g) :
    ∃ e : ℕ, 0 < e ∧ ∀ i, ∀ z ∈ preDisc r, g i (z+(e:ℂ)*turn) = g i z := by
  obtain ⟨p,t⟩ := turn_perm a h l
  have k (n : ℕ) (i : ι) (z : ℂ) (w : z ∈ preDisc r) :
      g i (z+(n:ℂ)*turn) = g ((p^n) i) z := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,t _ _ (by
        simpa only [Int.cast_natCast] using preDisc.int_shift w n),ih,pow_succ,Equiv.Perm.mul_apply]
  exact ⟨orderOf p,orderOf_pos _,fun i z w => by rw [k _ _ _ w,pow_orderOf_eq_one]; rfl⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem periodic_on {f : ℂ → V} {e : ℕ} (h : ∀ z ∈ preDisc r, f (z+(e:ℂ)*turn) = f z)
    {z w : ℂ} (k : (e:ℂ)*z ∈ preDisc r) (l : exp w = exp z) :
    f ((e:ℂ)*w) = f ((e:ℂ)*z) := by
  obtain ⟨n,u⟩ := exp_eq_exp_iff_exists_int.mp l
  change w = z + (n:ℂ)*turn at u
  rw [u]
  clear u l w
  have b (n : ℤ) : (e:ℂ)*(z + (n:ℂ)*turn) ∈ preDisc r := by
    convert preDisc.int_shift k ((e:ℤ)*n) using 1
    push_cast
    ring_nf
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    convert (h _ (b n)).trans ih using 2
    push_cast
    ring_nf
  | pred n ih =>
    refine Eq.trans (h _ (b (-(n:ℤ)-1))).symm ?_
    convert ih using 2
    push_cast
    ring_nf

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
