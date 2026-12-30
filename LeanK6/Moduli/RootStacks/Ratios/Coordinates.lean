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

public import LeanK6.Moduli.RootStacks.Ratios.Affine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

variable [Algebra ℂ R] [Algebra ℂ S]

namespace Data

theorem chain_chart (q : Coarse T R) (h : i ≠ j) (g : i ≠ a) (k : Fin m) :
    q.num i k j * q.den i a j * q.den i k a =
      q.num i a j * q.num i k a * q.den i k j := by
  rcases (show IsUnit (q.num i a j) ∨ IsUnit (q.den i a j) from q.fraction_unit i a j) with l|l
  · let t := (↑l.unit⁻¹ : R) * q.den i a j
    have ht : q.num i a j * t = q.den i a j := by
      rw [show t = _ from rfl,← mul_assoc,l.mul_val_inv,one_mul]
    have h' : q.Reads i j a t := by
      apply l.mul_right_inj.mp
      rw [q.reciprocal h g,← mul_assoc,ht]
    have e := Coarse.Reads.affine g h (Coarse.Reads.zero q i a) h' k
    rw [zero_mul,sub_zero,sub_zero] at e
    rw [mul_assoc (q.num i a j),e,← mul_assoc,← mul_assoc,ht]; ring
  obtain ⟨t,p⟩ := Coarse.Reads.of_unit l
  have e := Coarse.Reads.affine h g (Coarse.Reads.zero q i j) p k
  rw [zero_mul,sub_zero,sub_zero] at e
  rw [mul_right_comm,e,p]; ring

def coordinates (q : Coarse T R) : Data m R where
  num := q.num
  den := q.den
  coprime i k j := by
    rcases (show IsUnit (q.num i k j) ∨ IsUnit (q.den i k j) from q.fraction_unit i k j) with l|l
    · exact ⟨(↑l.unit⁻¹ : R),0,by rw [l.val_inv_mul,zero_mul,add_zero]⟩
    exact ⟨0,(↑l.unit⁻¹ : R),by rw [l.val_inv_mul,zero_mul,zero_add]⟩
  diag i k := by rw [Coarse.num,Coarse.fraction,dite_eq_left rfl]
  zero i j := by rw [Coarse.Reads.zero q i j,zero_mul]
  one h := by rw [Coarse.Reads.one q h,one_mul]
  reciprocal h g := q.reciprocal h g
  flip h k := by
    have e := Coarse.Reads.affine h h.symm (Coarse.Reads.one q h) (Coarse.Reads.zero q _ _) k
    linear_combination -e
  chain h g k := chain_chart q h g k

theorem coordinates_push (q : Coarse T R) (f : R →+* S) :
    (coordinates q).push f = coordinates (q.push f) := by
  have e : (fun i k j => f (q.num i k j)) = (q.push f).num :=
    funext fun i => funext fun k => funext fun j => Coarse.num_map f q i k j
  have g : (fun i k j => f (q.den i k j)) = (q.push f).den :=
    funext fun i => funext fun k => funext fun j => Coarse.den_map f q i k j
  unfold push
  simp only [coordinates,e,g]

variable {d e : Data m R}

def Fits (d : Data m R) (U : Tree m) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ k ∈ U.join i j, IsUnit (d.den i k j)

omit [Algebra ℂ R] in
theorem Fits.transfer (h : d.Fits U) (he : d.Rel e) : e.Fits U := by
  intro i j g k hk
  obtain ⟨z,_,t⟩ := he.scale i k j
  rw [t]
  exact z.isUnit.mul (h i j g k hk)

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem Fits.push (h : d.Fits U) (f : R →+* S) : (d.push f).Fits U :=
  fun i j g k hk => (h i j g k hk).map f

theorem fits_iff (q : Coarse T R) : (coordinates q).Fits U ↔ q.Meets U :=
  overlap_iff.symm

theorem fits (q : Coarse T R) : (coordinates q).Fits T := (fits_iff q).mpr q.meets_self


theorem eq_of_rel {q p : Coarse T R} (h : (coordinates q).Rel (coordinates p)) : q = p := by
  apply Coarse.ext
  · funext s
    have v : (coordinates q).Reads _ _ _ (q.shape s) := Coarse.Reads.slot q s
    exact (v.transfer h).unique (Coarse.Reads.slot p s)
  · funext V
    have v : (coordinates q).Reads _ _ _ (q.normal V) := Coarse.Reads.axis_normal q V
    exact (v.transfer h).unique (Coarse.Reads.axis_normal p V)

theorem common_iff {q : Coarse T R} {p : Coarse U R} :
    q.Common p ↔ (coordinates q).Rel (coordinates p) := by
  refine ⟨fun h => h.cross,?_⟩
  intro h
  have o : q.Meets U := (fits_iff q).mp ((fits p).transfer h.symm)
  have v : q.Common (q.move U o) := ⟨o,rfl⟩
  have e : (coordinates q).Rel (coordinates (q.move U o)) := v.cross
  exact ⟨o,eq_of_rel (h.symm.trans e)⟩

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
