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

public import LeanK6.Moduli.RootStacks.Fibers.FirstOrder

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

namespace Data

namespace Moving
open TrivSqZeroExt

variable {d : Data m R} {A B : Distance m} {l : Option (Fin m)}
variable {p q : Infinitesimal d}

theorem Coordinate.germ (c : p.Coordinate l A u) (h : At d l A) : p.Germ l := by
  cases l with
  | some i =>
    change Input d i A at h
    let x := d.read A.a i A.b
    have e : p.num A.a A.b = (inl x + inr u) * p.den A.a A.b := c
    have f : (reduction p).AffineAt A.a A.b (x+0) := by
      change (p.num A.a A.b).fst = (x+0) * (p.den A.a A.b).fst
      rw [e,fst_mul,fst_add,fst_inl,fst_inr]
    have g : (marked d (some i)).AffineAt A.a A.b (x+0) := by
      rw [add_zero]
      exact h.finite
    have unit : ∀ ⦃j⦄, i ≠ j → IsUnit (1 - rate d i A j * 0) := by simp
    exact (h.unique f unit).trans (h.unique g unit).symm
  | none =>
    change Output d A at h
    have e : p.den A.a A.b = inr u * p.num A.a A.b := c
    have f : (reduction p).ReciprocalAt A.a A.b 0 := by
      change (p.den A.a A.b).fst = 0 * (p.num A.a A.b).fst
      rw [e,fst_mul,fst_inr]
    have g : (marked d none).ReciprocalAt A.a A.b 0 := by simp [marked,ReciprocalAt]
    have unit : ∀ i, IsUnit (1 - d.read A.a i A.b * 0) := by simp
    exact (h.unique f unit).trans (h.unique g unit).symm

theorem Coordinate.same_point (c : p.Coordinate l A u) (z : q.Coordinate l A u)
    (h : At d l A) : p.Same q := by
  cases l with
  | some i =>
    change Input d i A at h
    change p.AffineAt _ _ (inl _ + inr u) at c
    change q.AffineAt _ _ (inl _ + inr u) at z
    rw [← dual_read_eq h.finite] at c z
    have e : ∀ ⦃j⦄, i ≠ j → IsUnit (1 - rate (overDual d) i A j * inr u) :=
      fun _ _ => unit_near _ _
    exact (h.dual.unique c e).trans (h.dual.unique z e).symm
  | none =>
    change Output d A at h
    have e : ∀ i, IsUnit (1 - (overDual d).read A.a i A.b * inr u) :=
      fun _ => unit_near _ _
    exact (h.dual.unique c e).trans (h.dual.unique z e).symm

theorem At.lifts (h : At d l A) (u : R) : ∃ p : Infinitesimal d, p.Coordinate l A u := by
  cases l with
  | some i =>
    change Input d i A at h
    have e : ∀ ⦃j⦄, i ≠ j → IsUnit (1 - rate (overDual d) i A j * inr u) :=
      fun _ _ => unit_near _ _
    have c := h.dual.translate_at (inr u) e
    rw [dual_read_eq h.finite] at c
    exact ⟨_,c⟩
  | none =>
    change Output d A at h
    exact ⟨_,h.dual.translate_at (inr u) (fun _ => unit_near _ _)⟩

theorem exists_scalar {a b : DualNumber R} {z : R}
    (h : IsUnit b.fst) (e : a.fst = z * b.fst) :
    ∃ v : R, a = (inl z + inr v) * b := by
  have r := isUnit_iff_isUnit_fst.mpr h
  let t := a * (↑r.unit⁻¹ : DualNumber R)
  have c : a = t * b := by dsimp [t]; rw [mul_assoc,r.val_inv_mul,mul_one]
  have k : t.fst = z := by
    apply h.mul_left_inj.mp
    rw [← e]
    exact ((fst_mul t b).symm).trans (congrArg TrivSqZeroExt.fst c.symm)
  refine ⟨t.snd,?_⟩
  conv_lhs => rw [c]
  rw [← k,inl_fst_add_inr_snd_eq]

theorem Germ.exists_coordinate (g : p.Germ l) (h : At d l A) :
    ∃ u, p.Coordinate l A u := by
  cases l with
  | some i =>
    change Input d i A at h
    have r : (reduction p).AffineAt A.a A.b (d.read A.a i A.b) := by
      apply h.finite.unit.mul_left_inj.mp
      change (reduction p).num A.a A.b * d.den A.a i A.b = _
      have k := g A.ne
      change (reduction p).num A.a A.b * d.den A.a i A.b =
        d.num A.a i A.b * (reduction p).den A.a A.b at k
      rw [k,h.finite]; ring
    exact exists_scalar (r.unit A.ne) r
  | none =>
    have r : (reduction p).ReciprocalAt A.a A.b 0 := by
      have k := g A.ne
      change (reduction p).num A.a A.b * 0 = 1 * (reduction p).den A.a A.b at k
      rw [mul_zero,one_mul] at k
      exact k.symm.trans (zero_mul _).symm
    obtain ⟨v,t⟩ := exists_scalar (a:=p.den A.a A.b) (b:=p.num A.a A.b) (z:=0)
      (r.unit A.ne) r
    rw [inl_zero,zero_add] at t
    exact ⟨v,t⟩

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
