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

public import LeanK6.SphereIntegrality.Arithmetic.NoDrop

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A local inertia matrix is determined to be the identity if the
curve comparison detects full rank at d+1 points above it. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Curve
open Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def invRank (T : End ℂ V) := finrank ℂ (LinearMap.ker (T-1))

theorem fixed_all (T : End ℂ V) (h : invRank T = finrank ℂ V) : T = 1 := by
  have e : LinearMap.ker (T-1) = ⊤ := Submodule.eq_top_of_finrank_eq h
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp e)

structure Survey (T : End ℂ V) where
  B : Type
  [finite : Fintype B]
  source : Spectrum (finrank ℂ V) B
  target : Spectrum (finrank ℂ V) B
  full : source.Full
  agree : source.Same target
  above : Finset B
  many : finrank ℂ V < above.card
  stalk : ∀ b ∈ above, target.rank b = invRank T

theorem Survey.trivial {T : End ℂ V} (s : Survey T) : T = 1 := by
  letI := s.finite
  exact fixed_all T (Spectrum.detects s.source s.target s.agree s.full s.above s.many s.stalk)

theorem transported {Γ Δ : Type*} [Group Γ] [Group Δ] {m : ℕ}
    (s : Set Γ) (δ : Γ →* Δ) (θ : Δ →* End ℂ V)
    (tests : ∀ t : s, Nonempty (Survey (θ (δ (t.val^m))))) :
    ∀ t : s, (θ.comp δ) (t.val^m) = 1 :=
  fun t => (tests t).some.trivial

end Curve
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
An auxiliary twist with H⁰ zero kills all but one boundary stalk on the curve. The
calculation of local Euler factors assumes that the selected source stalk is full and
pure.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace Curve
open scoped Classical

theorem weight_iff {n : ℕ} (f : Fin n → ℂ) (h : weight f = n) : ∀ i, ‖f i‖ = 1 := by
  intro i
  by_contra bad
  have e : weight f < ∑ _ : Fin n, 1 := by
    apply Finset.sum_lt_sum
    · intro j _
      split_ifs <;> simp
    exact ⟨i,Finset.mem_univ _,by simp [bad]⟩
  simpa [h] using e

namespace Spectrum
variable {d : ℕ} (A C : Spectrum d Unit)

theorem singleton (h : A.Same C) (a : A.Full) (z : A.fixed = 0) :
    C.Full := by
  have zero := weight_le A.zero
  have top := weight_le (C.localFrob ())
  have eq := equality A C h
  have fw : weight (A.localFrob ()) = d :=
    (weight_full _ (a ()).2).trans (a ()).1
  simp only [Fintype.sum_unique] at eq
  change weight A.zero + weight (C.localFrob ()) = weight C.zero + weight (A.localFrob ()) at eq
  rw [fw] at eq
  have k := C.le ()
  rintro ⟨⟩
  change C.rank () = d ∧ ∀ i, ‖C.localFrob () i‖ = 1
  exact ⟨by omega,weight_iff _ (by omega)⟩

def clipped (f : ℂ → ℂ) (z : ℂ) := if ‖z‖ = 1 then f z else 0

theorem only_local (a : A.Full) (z : A.fixed = 0) (f : ℂ → ℂ) :
    A.evaluate (clipped f) = -∑ i, f (A.localFrob () i) := by
  have zero : ∑ i, clipped f (A.zero i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact False.elim (by have q := i.isLt; omega)
  have pos : ∑ i, A.sign i * clipped f (A.positive i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [clipped,A.pure i]
  change (∑ i, clipped f (A.zero i)) + (∑ i, A.sign i * clipped f (A.positive i)) -
    (∑ b, ∑ i, clipped f (A.localFrob b i)) = _
  rw [zero,pos,Fintype.sum_unique,zero_add,zero_sub]
  change -(∑ i, clipped f (A.localFrob () i)) = _
  simp [clipped,(a ()).2]

theorem local_all (h : A.Same C) (a : A.Full) (z : A.fixed = 0) (w : C.fixed = 0)
    (f : ℂ → ℂ) :
    (∑ i, f (A.localFrob () i)) = ∑ i, f (C.localFrob () i) := by
  have c := singleton A C h a z
  have e := Same.eval A C h (clipped f) (by simp [clipped])
  rwa [only_local A a z,only_local C c w,neg_inj] at e

def roots : Multiset ℂ := Finset.univ.val.map (A.localFrob ())

theorem local_roots (h : A.Same C) (a : A.Full) (z : A.fixed = 0) (w : C.fixed = 0) :
    A.roots = C.roots := by
  apply Multiset.ext.mpr
  intro u
  have count (n : ℕ) (v : Fin n → ℂ) :
      ((Finset.univ.val.map v).count u : ℂ) =
      ∑ i, if v i = u then (1 : ℂ) else 0 := by
    have aux (s : Multiset (Fin n)) : ((s.map v).count u : ℂ) =
        (s.map (fun i => if v i = u then (1 : ℂ) else 0)).sum := by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons i s ih =>
        by_cases he : v i = u
        · simp [he,ih,add_comm]
        · simp [he,Ne.symm he,ih]
    exact aux Finset.univ.val
  apply Nat.cast_injective (R := ℂ)
  rw [roots,roots,count,count]
  exact local_all A C h a z w (fun t => if t = u then 1 else 0)

end Spectrum
end Curve
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
