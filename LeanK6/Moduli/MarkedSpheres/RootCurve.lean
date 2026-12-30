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

public import LeanK6.Moduli.MarkedSpheres.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

structure RootCurve (m r : ℕ) where
  tree : Tree m
  base : Curves m
  mem : base ∈ tree.locus
  coeff : Index m → ℂˣ
  sectionVal : Index m → ℂ
  power : ∀ k, (coeff k : ℂ) * sectionVal k ^ r = sectionAt tree base k

namespace RootCurve

variable {A B D : RootCurve m r}

structure Arrow (hm : 2 ≤ m) (A B : RootCurve m r) where
  eq : B.base = A.base
  scale : Index m → ℂ
  ne : ∀ k, scale k ≠ 0
  linear : ∀ k, (A.coeff k : ℂ) * scale k ^ r =
    changeAt hm B.tree A.tree A.base k * (B.coeff k : ℂ)
  sections : ∀ k, scale k * B.sectionVal k = A.sectionVal k

namespace Arrow
variable {hm : 2 ≤ m}

@[ext] theorem ext {f g : Arrow hm A B} (e : ∀ k, f.scale k = g.scale k) : f = g := by
  cases f
  cases g
  congr
  exact funext e

def identity (hm : 2 ≤ m) (A : RootCurve m r) : Arrow hm A A where
  eq := rfl
  scale := fun _ => 1
  ne _ := one_ne_zero
  linear k := by rw [change_self hm _ A.mem,one_pow,mul_one,one_mul]
  sections _ := one_mul _

def join (f : Arrow hm A B) (g : Arrow hm B D) : Arrow hm A D where
  eq := g.eq.trans f.eq
  scale k := f.scale k * g.scale k
  ne k := mul_ne_zero (f.ne k) (g.ne k)
  linear k := by
    have e := g.linear k
    rw [f.eq] at e
    have b : A.base ∈ B.tree.locus := f.eq ▸ B.mem
    have d : A.base ∈ D.tree.locus := (g.eq.trans f.eq) ▸ D.mem
    rw [mul_pow,← mul_assoc,f.linear,mul_assoc,e,← mul_assoc,mul_comm (changeAt hm _ _ _ k),
      change_trans hm d b A.mem]
  sections k := by rw [mul_assoc,g.sections,f.sections]

def inverse (f : Arrow hm A B) : Arrow hm B A where
  eq := f.eq.symm
  scale k := (f.scale k)⁻¹
  ne k := inv_ne_zero (f.ne k)
  linear k := by
    have b : A.base ∈ B.tree.locus := f.eq ▸ B.mem
    apply mul_right_cancel₀ (pow_ne_zero r (f.ne k))
    rw [f.eq,inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero r (f.ne k)),mul_one,
      mul_assoc,f.linear,← mul_assoc,change_trans hm A.mem b A.mem,change_self hm A.tree A.mem,one_mul]
  sections k := by rw [← f.sections,inv_mul_cancel_left₀ (f.ne k)]

end Arrow

@[instance_reducible] def category (hm : 2 ≤ m) (r : ℕ) : Groupoid (RootCurve m r) where
  Hom A B := Arrow hm A B
  id := Arrow.identity hm
  comp := Arrow.join
  inv := Arrow.inverse
  assoc f g h := Arrow.ext fun i => mul_assoc (f.scale i) (g.scale i) (h.scale i)
  id_comp _ := Arrow.ext fun _ => one_mul _
  comp_id _ := Arrow.ext fun _ => mul_one _
  inv_comp f := Arrow.ext fun i => inv_mul_cancel₀ (f.ne i)
  comp_inv f := Arrow.ext fun i => mul_inv_cancel₀ (f.ne i)

end RootCurve

end LeanK6.Divisibility.Moduli
end
