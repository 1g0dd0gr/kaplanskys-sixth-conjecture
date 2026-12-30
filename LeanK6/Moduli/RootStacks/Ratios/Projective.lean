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

public import LeanK6.Moduli.RootStacks.Equations.Residue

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

structure Data (m : ℕ) (R : Type) [CommRing R] where
  num : Fin m → Fin m → Fin m → R
  den : Fin m → Fin m → Fin m → R
  coprime : ∀ i k j, IsCoprime (num i k j) (den i k j)
  diag : ∀ i k, num i k i = 0
  zero : ∀ i j, num i i j = 0
  one : ∀ {i j}, i ≠ j → num i j j = den i j j
  reciprocal : ∀ {i j k}, i ≠ j → i ≠ k →
    num i k j * num i j k = den i k j * den i j k
  flip : ∀ {i j}, i ≠ j → ∀ k,
    (den i k j - num i k j) * den j k i = num j k i * den i k j
  chain : ∀ {i j a}, i ≠ j → i ≠ a → ∀ k,
    num i k j * den i a j * den i k a = num i a j * num i k a * den i k j

namespace Data

variable {d e p : Data m R}

def push (d : Data m R) (f : R →+* S) : Data m S where
  num i k j := f (d.num i k j)
  den i k j := f (d.den i k j)
  coprime i k j := (d.coprime i k j).map f
  diag i k := by rw [d.diag,map_zero]
  zero i j := by rw [d.zero,map_zero]
  one h := by rw [d.one h]
  reciprocal h g := by rw [← map_mul,← map_mul,d.reciprocal h g]
  flip h k := by rw [← map_sub,← map_mul,← map_mul,d.flip h]
  chain h g k := by simp only [← map_mul,d.chain h g]

def Rel (d e : Data m R) : Prop :=
  ∀ i k j, d.num i k j * e.den i k j = e.num i k j * d.den i k j

theorem proportional {a b c t : R} (h : IsCoprime a b) (g : IsCoprime c t)
    (e : a * t = c * b) : ∃ z : Rˣ, c = z.val * a ∧ t = z.val * b := by
  obtain ⟨u,v,f⟩ := h
  let z := u*c + v*t
  have hc : z * a = c := by
    rw [show z * a = u*c*a + v*(a*t) by dsimp [z]; ring,e]
    rw [show u*c*a + v*(c*b) = c*(u*a + v*b) by ring,f,mul_one]
  have ht : z * b = t := by
    rw [show z * b = u*(c*b) + v*t*b by dsimp [z]; ring,← e]
    rw [show u*(a*t) + v*t*b = t*(u*a + v*b) by ring,f,mul_one]
  obtain ⟨x,y,l⟩ := g
  have hz : z * (x*a + y*b) = 1 := by
    rw [show z * (x*a + y*b) = x*(z*a) + y*(z*b) by ring,hc,ht,l]
  exact ⟨Units.mkOfMulEqOne _ _ hz,hc.symm,ht.symm⟩

theorem Rel.scale (h : d.Rel e) (i k j : Fin m) :
    ∃ z : Rˣ, e.num i k j = z.val * d.num i k j ∧ e.den i k j = z.val * d.den i k j :=
  proportional (d.coprime i k j) (e.coprime i k j) (h i k j)

@[refl] theorem Rel.refl (d : Data m R) : d.Rel d := fun _ _ _ => rfl

@[symm] theorem Rel.symm (h : d.Rel e) : e.Rel d := fun i k j => (h i k j).symm

theorem Rel.trans (h : d.Rel e) (g : e.Rel p) : d.Rel p := by
  intro i k j
  obtain ⟨z,n,t⟩ := g.scale i k j
  rw [t,n,← mul_assoc,mul_comm _ z.val,mul_assoc,h,mul_assoc]

theorem Rel.push (h : d.Rel e) (f : R →+* S) : (d.push f).Rel (e.push f) := by
  intro i k j
  change f (d.num i k j) * f (e.den i k j) = f (e.num i k j) * f (d.den i k j)
  simpa only [map_mul] using congrArg f (h i k j)

theorem push_id (d : Data m R) : d.push (RingHom.id R) = d := rfl

theorem push_comp {A : Type} [CommRing A] (d : Data m R) (f : R →+* S) (g : S →+* A) :
    (d.push f).push g = d.push (g.comp f) := rfl

end Data


end LeanK6.Divisibility.RootAlgebra.Ratios
end
