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

public import LeanK6.Moduli.RootStacks.Equations.Reads

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

open LeanK6.PeriodMaps.Spheres
namespace Coarse

variable {i j k a b : Fin m} {q : Coarse T R} {u v w : R}


namespace Reads

theorem compose_complex {q : Coarse T ℂ} {u v w : ℂ} (h : i ≠ j) (g : a ≠ b)
    (ha : q.Reads i a j u) (hb : q.Reads i b j v) (hk : q.Reads a k b w) :
    q.Reads i k j (u + (v-u)*w) := by
  rw [complex] at ha hb hk ⊢
  rcases ha with ⟨ha,rfl⟩
  rcases hb with ⟨hb,rfl⟩
  rcases hk with ⟨hk,rfl⟩
  obtain ⟨y,e⟩ := forget_surjective 1 q.curve
  rw [← e,coords_forget] at ha hb hk ⊢
  exact Moduli.compose y h g ha hb hk

theorem rebase_complex {q : Coarse T ℂ} {u v : ℂ} (h : i ≠ j)
    (ha : q.Reads i a j u) (hb : q.Reads i b j v) (ne : u ≠ v)
    (hk : q.den i k j ≠ 0) : q.den a k b ≠ 0 := by
  rw [complex] at ha hb
  rcases ha with ⟨ha,rfl⟩
  rcases hb with ⟨hb,rfl⟩
  have t := (q.fraction_finite i k j).mp (isUnit_iff_ne_zero.mpr hk)
  apply ((q.fraction_finite a k b).mpr ?_).ne_zero
  obtain ⟨y,e⟩ := forget_surjective 1 q.curve
  rw [← e,coords_forget] at ha hb ne t ⊢
  exact (Moduli.rebase y h ha hb ne t).1

theorem affine_complex {q : Coarse T ℂ} {u v : ℂ} (h : i ≠ j) (g : a ≠ b)
    (ha : q.Reads i a j u) (hb : q.Reads i b j v) (k : Fin m) :
    (q.num i k j - u * q.den i k j) * q.den a k b =
      (v - u) * q.num a k b * q.den i k j := by
  by_cases z : q.den a k b = 0
  · by_cases ne : u = v
    · rw [z,ne,sub_self,mul_zero,zero_mul,zero_mul]
    have t := not_ne_iff.mp (mt (rebase_complex h ha hb ne (k:=k)) (not_ne_iff.mpr z))
    rw [z,t,mul_zero,mul_zero]
  obtain ⟨w,r⟩ := of_unit (isUnit_iff_ne_zero.mpr z)
  rw [compose_complex h g ha hb r,r]
  ring

variable [Algebra ℂ R]

theorem affine (h : i ≠ j) (g : a ≠ b) (ha : q.Reads i a j u) (hb : q.Reads i b j v) (k : Fin m) :
    (q.num i k j - u * q.den i k j) * q.den a k b =
      (v - u) * q.num a k b * q.den i k j := by
  have o : (denominatorTest T i a j * denominatorTest T i b j).Open q :=
    Test.open_mul.mpr ⟨ha.unit,hb.unit⟩
  obtain ⟨A,_,_,d,x,ox,f,rfl⟩ := Test.specialize o
  obtain ⟨s,hs⟩ := of_unit (q:=x) (i:=i) (k:=a) (j:=j) (Test.open_mul.mp ox).1
  obtain ⟨t,ht⟩ := of_unit (q:=x) (i:=i) (k:=b) (j:=j) (Test.open_mul.mp ox).2
  rw [ha.unique (hs.map f),hb.unique (ht.map f)]
  have eq : (x.num i k j - s * x.den i k j) * x.den a k b =
      (t - s) * x.num a k b * x.den i k j := by
    apply d.equal
    intro l
    simp only [map_mul,map_sub,num_map,den_map]
    exact affine_complex h g (hs.map l) (ht.map l) k
  simpa only [map_mul,map_sub,num_map,den_map] using congrArg f eq

theorem compose (h : i ≠ j) (g : a ≠ b) (ha : q.Reads i a j u) (hb : q.Reads i b j v)
    (hk : q.Reads a k b w) : q.Reads i k j (u + (v-u)*w) := by
  apply hk.unit.mul_left_inj.mp
  have e := affine h g ha hb k
  rw [hk,sub_mul] at e
  rw [sub_eq_iff_eq_add.mp e]; ring

theorem rebase (h : i ≠ j) (g : a ≠ b) (ha : q.Reads i a j u) (hb : q.Reads i b j v)
    (hk : q.Reads i k j w) {z : R} (e : z * (v-u) = 1) : q.Reads a k b (z * (w-u)) := by
  apply hk.unit.mul_left_inj.mp
  have t := affine h g ha hb k
  rw [hk,← sub_mul] at t
  calc
    _ = z * ((v-u) * q.num a k b * q.den i k j) := by
      rw [← mul_assoc,← mul_assoc,e,one_mul]
    _ = _ := by rw [← t]; ring

end Reads
end Coarse

end LeanK6.Divisibility.RootAlgebra
end
