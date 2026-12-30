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

public import LeanK6.SphereIntegrality.Arithmetic.GeometricTwist
public import LeanK6.SphereIntegrality.Arithmetic.Lisse

@[expose] public section

/-! # Finite values of unramified twists

The ratio of the two determinants is a fixed positive power of the
twist. The resulting finite set of possible twists has discrete
topology in either coefficient field.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
open Module Constituent.Extension Adjoint
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6300
set_option synthInstance.maxHeartbeats 150000

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (R T : G →* End ℂ V)
    (A : End ℂ V) (inv : Function.Bijective A)
    (u : G → ℂ) (act : ∀ g, action R T g A = u g • A)

include act in
theorem conjugate (g : G) :
    (LinearEquiv.ofBijective A inv).conj (u g • T g) = R g := by
  let e := LinearEquiv.ofBijective A inv
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  change e ((u g • T g) (e.symm (e v))) = R g (A v)
  rw [e.symm_apply_apply,LinearMap.smul_apply,map_smul]
  have h : R g * A * T g⁻¹ = u g • A := act g
  have a : R g * A = u g • (A * T g) := by
    simpa only [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,smul_mul_assoc] using
      congrArg (fun b => b * T g) h
  exact LinearMap.congr_fun a.symm v

include inv act in
theorem trace (g : G) : character R g = u g * character T g := by
  rw [character, ← conjugate R T A inv u act g,LinearMap.trace_conj',map_smul,smul_eq_mul]
  rfl

include inv act in
theorem finite (r : (Set.range (detChar R)).Finite) (t : (Set.range (detChar T)).Finite) :
    (Set.range u).Finite := by
  classical
  let I := Set.range (detChar R)
  let J := Set.range (detChar T)
  let f (x : ℂˣ × ℂˣ) := x.1.val / x.2.val
  have h := ((r.prod t).image f).biUnion (fun z _ =>
    (Polynomial.nthRootsFinset (finrank ℂ V) z).finite_toSet)
  refine h.subset ?_
  rintro _ ⟨g,rfl⟩
  let a := (detChar R g,detChar T g)
  have m : a ∈ I ×ˢ J := ⟨Set.mem_range_self _,Set.mem_range_self _⟩
  refine Set.mem_biUnion (Set.mem_image_of_mem f m) ?_
  rw [Finset.mem_coe,Polynomial.mem_nthRootsFinset finrank_pos]
  apply (eq_div_iff (detChar T g).ne_zero).mpr
  change u g ^ finrank ℂ V * LinearMap.det (T g) = LinearMap.det (R g)
  rw [← conjugate R T A inv u act g]
  exact (LinearMap.det_smul _ _).symm.trans
    (LinearMap.det_conj (u g • T g) (LinearEquiv.ofBijective A inv)).symm

variable [TopologicalSpace G] [IsTopologicalGroup G]
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)

include act in
theorem continuous (ne : A ≠ 0) (a : Lisse σ R) (b : Lisse σ T) :
    Continuous fun g => σ (u g) := by
  obtain ⟨x,hx⟩ := not_forall.mp (fun h : ∀ x, A x = 0 => ne (LinearMap.ext h))
  obtain ⟨f,hf⟩ := dual_vector (K:=ℂ) (A x) hx
  let d := finBasis ℂ V
  have eq : (fun g => σ (u g)) =
      (fun g => ∑ i, σ (d.repr (T g⁻¹ x) i) * σ (f (R g (A (d i))))) := by
    funext g
    have read : f (R g (A (T g⁻¹ x))) = u g := by
      change f (action R T g A x) = _
      rw [act,LinearMap.smul_apply,map_smul,hf,smul_eq_mul,mul_one]
    conv => lhs; rw [← read, ← d.sum_repr (T g⁻¹ x)]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rw [eq]
  exact continuous_finsetSum _ (fun i _ =>
    ((b x (d.coord i)).comp continuous_inv).mul (a (A (d i)) f))

omit [IsTopologicalGroup G] in
theorem change_place (fin : (Set.range u).Finite) (live : Continuous fun g => σ (u g)) :
    Continuous fun g => φ (u g) := by
  let S := σ '' Set.range u
  haveI : Finite S := fin.image σ
  haveI : DiscreteTopology S := inferInstance
  let m : G → S := fun g => ⟨σ (u g),Set.mem_image_of_mem σ (Set.mem_range_self _)⟩
  let t : S → PadicAlgCl l := fun z => φ (σ.symm z.val)
  have eq : (fun g => φ (u g)) = t ∘ m := by
    funext g
    exact congrArg φ (σ.symm_apply_apply _).symm
  rw [eq]
  exact (continuous_of_discreteTopology (f:=t)).comp (live.subtype_mk _)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Twist
end
