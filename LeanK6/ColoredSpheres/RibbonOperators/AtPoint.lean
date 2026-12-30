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

public import LeanK6.ColoredSpheres.BarComplex.Localized
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! # Lifting the central residue map to the local algebra -/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Stalk
universe u v w
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B] [Algebra k R] [Algebra k B]
  [Algebra R B] [IsScalarTower k R B] (m : Ideal R)
variable [m.IsMaximal] (r : R →ₐ[k] k) (hr : ∀ x, r x = 0 ↔ x ∈ m)
  (D : Type*) [CommRing D] [Algebra R D] [IsLocalization m.primeCompl D] [IsLocalRing D]

include hr in
theorem local_point :
    ∃ s : D →+* k, (∀ a, s (algebraMap R D a) = r a) ∧
      (∀ x ∈ IsLocalRing.maximalIdeal D, s x = 0) ∧ Function.Surjective s := by
  have hu (a : m.primeCompl) : IsUnit (r.toRingHom a) :=
    isUnit_iff_ne_zero.mpr (fun h => a.property ((hr _).mp h))
  let s : D →+* k := IsLocalization.lift hu
  have h (a : R) : s (algebraMap R D a) = r a := IsLocalization.lift_eq hu a
  refine ⟨s,h,?_,fun x => ⟨algebraMap R D (algebraMap k R x),(h _).trans (r.commutes x)⟩⟩
  intro x hx
  obtain ⟨⟨a,t⟩,rfl⟩ := IsLocalization.mk'_surjective m.primeCompl x
  have ha := (IsLocalization.AtPrime.mk'_mem_maximal_iff D m a t).mp hx
  unfold s
  rw [IsLocalization.lift_mk',show r.toRingHom a = 0 from (hr a).mpr ha,zero_mul]

variable {F : Type*} [Ring F] [Algebra k F] (q : B →ₐ[k] F)
  (hq : ∀ a : R, ∀ x, q (a • x) = r a • q x)
  (s : D →+* k) (hs : ∀ a, s (algebraMap R D a) = r a)

omit [m.IsMaximal] [IsLocalization m.primeCompl D] [IsLocalRing D] in
include hq hs in
theorem point_map :
    ∃ p : D ⊗[R] B →+* F, (∀ a x, p (a ⊗ₜ[R] x) = s a • q x) ∧
      (∀ a : D, ∀ x, p (a • x) = s a • p x) := by
  letI : Algebra R F := ((algebraMap k F).comp r.toRingHom).toAlgebra' (fun a b => Algebra.commutes (r a) b)
  let l : D →ₐ[R] F := {
    (algebraMap k F).comp s with
    commutes' := by
      intro a
      change algebraMap k F (s (algebraMap R D a)) = algebraMap k F (r a)
      rw [hs] }
  let g : B →ₐ[R] F := {
    q.toRingHom with
    commutes' := by
      intro a
      change q (algebraMap R B a) = algebraMap k F (r a)
      rw [Algebra.algebraMap_eq_smul_one,hq,map_one,Algebra.algebraMap_eq_smul_one] }
  let p := Algebra.TensorProduct.lift l g (fun a x => Algebra.commutes (s a) (q x))
  have hp (a x) : p (a ⊗ₜ[R] x) = s a • q x :=
    (Algebra.smul_def (s a) (q x)).symm
  refine ⟨p.toRingHom,hp,?_⟩
  intro a x
  change p (a • x) = s a • p x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]
  | tmul b y => rw [TensorProduct.smul_tmul',smul_eq_mul,hp,hp,map_mul,mul_smul]

end Stalk
end LeanK6.ColoredSpheres.Braid


