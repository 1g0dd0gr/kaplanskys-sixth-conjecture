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

public import LeanK6.Moduli.RootStacks.Equations.SewLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

open LeanK6.Divisibility.RootAlgebra.Frame

variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
    (u : Transport (glue J x y) (glue J x' y'))


theorem lifted (w : Choice J u) : map J (liftL J u w) (liftR J u w) = u := by
  apply Transport.ext
  intro k
  change (line J k).role.eval (liftL J u w).scale (liftR J u w).scale = _
  rcases relevant J k with rfl|⟨i,b,rfl⟩|⟨j,b,rfl⟩|h
  · rw [node_role,Role.eval,liftL,liftR]
    simp only [ite_true,mul_inv_cancel_left]
  · rw [left_role J _ b,Role.eval,liftL]
    exact ite_eq_right b
  · rw [right_role J _ b,Role.eval,liftR]
    exact ite_eq_right b
  · rw [h,Role.eval]
    have e := u.sections k
    dsimp only [glue] at e
    rw [h,Role.eval,Role.eval,mul_one] at e
    exact Units.ext e.symm

def Fiber := {p : Transport x x' × Transport y y' // map J p.1 p.2 = u}

def select (p : Fiber J u) : Choice J u :=
  ⟨p.val.1.scale (left J), ratio_eq p.val.1 _⟩

def fill (w : Choice J u) : Fiber J u :=
  ⟨(liftL J u w,liftR J u w),lifted J u w⟩

theorem fill_select (p : Fiber J u) : fill J u (select J u p) = p := by
  rcases p with ⟨⟨f,g⟩,e⟩
  subst u
  apply Subtype.ext
  apply Prod.ext
  · apply Transport.ext
    intro i
    change (if i = left J then f.scale (left J)
      else (line J (leftSlot J i)).role.eval f.scale g.scale) = f.scale i
    split
    next b => rw [b]
    next b => rw [left_role J _ b,Role.eval]
  · apply Transport.ext
    intro j
    change (if j = right s then
        (f.scale (left J))⁻¹ * (line J (node J)).role.eval f.scale g.scale
      else (line J (rightSlot J j)).role.eval f.scale g.scale) = g.scale j
    split
    next b => rw [b,node_role,Role.eval,inv_mul_cancel_left]
    next b => rw [right_role J _ b,Role.eval]

theorem select_fill (w : Choice J u) : select J u (fill J u w) = w :=
  Subtype.ext (ite_eq_left rfl)

def splitFiber : Fiber J u ≃ Choice J u where
  toFun := select J u
  invFun := fill J u
  left_inv := fill_select J u
  right_inv := select_fill J u

def deck (w : Choice J u) : rootsOfUnity r R ≃ Choice J u where
  toFun ζ := ⟨ζ.val * w.val,by rw [mul_pow, (mem_rootsOfUnity _ _).mp ζ.property,one_mul,w.property]⟩
  invFun v := ⟨v.val / w.val,(mem_rootsOfUnity _ _).mpr (by rw [div_pow,v.property,w.property,div_self'])⟩
  left_inv ζ := Subtype.ext (mul_div_cancel_right _ _)
  right_inv v := Subtype.ext (div_mul_cancel _ _)

def sheet (w : Choice J u) : rootsOfUnity r R ≃ Fiber J u :=
  (deck J u w).trans (splitFiber J u).symm

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
