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

public import LeanK6.Moduli.RootStacks.Equations.SewBranch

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


variable [NeZero r]

variable {x : Coarse C R} {y : Coarse D R} {z : Frame G r R}
    (e : (weld (grafted J C D) x y).Common z.base) (u : z.sectionVal (node J) = 0)


theorem empty_unit {k : Index n} (e : (weld (grafted J C D) x y).Common z.base)
    (d : (line J k).role = .empty) : IsUnit (z.sectionVal k) := by
  have t := target_power J e k
  rw [d,Role.eval] at t
  exact (isUnit_pow_iff (NeZero.ne r)).mp (IsUnit.of_mul_eq_one_right _ t)

theorem empty_linear {k : Index n} (d : (line J k).role = .empty) :
    ((empty_unit J e d).unit)⁻¹ ^ r = target J e k := by
  apply mul_right_cancel (b:=(empty_unit J e d).unit ^ r)
  rw [← mul_pow,inv_mul_cancel,one_pow]
  symm
  apply Units.ext
  rw [Units.val_mul,Units.val_pow_eq_pow_val]
  exact (target_power J e k).trans (by rw [d,Role.eval,Units.val_one])

def reassemble : Frame.Transport (glue J (branchL J e u) (branchR J e u)) z where
  base := e
  scale k := if d : (line J k).role = .empty then ((empty_unit J e d).unit)⁻¹ else 1
  linear k := by
    let v := ((line J k).corr (grafted J C D)).val x y
    have h : v * target J e k = e.weight hn k * z.coeff k := mul_div_cancel _ _
    change (v * (line J k).role.eval (branchL J e u).coeff (branchR J e u).coeff) * _ =
      e.weight hn k * z.coeff k
    rw [← h,mul_assoc]
    apply congrArg (v * ·)
    split
    next d => rw [empty_linear J e d,d,Role.eval,one_mul]
    next d => rw [one_pow,mul_one,(retained J e u k d).1]
  sections k := by
    split
    next d =>
      change _ = (line J k).role.eval _ _
      rw [d,Role.eval]
      exact Units.inv_mul (empty_unit J e d).unit
    next d =>
      rw [Units.val_one,one_mul]
      exact (retained J e u k d).2.symm

omit [NeZero r] in
theorem in_divisor (x : Frame C r R) (y : Frame D r R) :
    (glue J x y).sectionVal (node J) = 0 :=
  Ratios.Clutch.gluing_zero J x y

theorem comes_from (z : Frame G r R) (u : z.sectionVal (node J) = 0) :
    ∃ (C : Tree t) (D : Tree s) (x : Frame C r R) (y : Frame D r R),
      Nonempty (Frame.Transport (glue J x y) z) := by
  suffices h : ∃ (C : Tree t) (D : Tree s) (x : Coarse C R) (y : Coarse D R),
      (weld (grafted J C D) x y).Common z.base by
    obtain ⟨C,D,x,y,e⟩ := h
    exact ⟨C,D,branchL J e u,branchR J e u,⟨reassemble J e u⟩⟩
  rcases subsingleton_or_nontrivial R with h|h
  · obtain ⟨C,_⟩ : ∃ C : Tree t, C.classOf = Curves.retain (outMap J) G.classOf :=
      Quotient.exists_rep _
    obtain ⟨D,_⟩ : ∃ D : Tree s, D.classOf = Curves.retain (inMap J) G.classOf :=
      Quotient.exists_rep _
    have unit (c : R) : IsUnit c := (Subsingleton.elim (1:R) c) ▸ isUnit_one
    let x : Coarse C R := ⟨0,0,unit _⟩
    let y : Coarse D R := ⟨0,0,unit _⟩
    exact ⟨C,D,x,y,unit _,Coarse.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have b : z.base.sectionAt (node J) = 0 := by
    rw [← z.power,u,zero_pow (NeZero.ne r),mul_zero]
  obtain ⟨C,D,g⟩ := exists_graft J z.base b
  refine ⟨C,D,getL g z.base,getR g z.base,?_⟩
  have a := weld_common (grafted J C D) g (.refl (getL g z.base)) (.refl (getR g z.base))
  rw [weld_get J g z.base b] at a
  exact a

theorem image_iff (z : Frame G r R) :
    (∃ (C : Tree t) (D : Tree s) (x : Frame C r R) (y : Frame D r R),
      Nonempty (Frame.Transport (glue J x y) z)) ↔ z.sectionVal (node J) = 0 := by
  refine ⟨?_,comes_from J z⟩
  rintro ⟨C,D,x,y,⟨f⟩⟩
  exact (f.scale (node J)).isUnit.mul_right_inj.mp
    ((f.sections _).trans ((in_divisor J x y).trans (mul_zero _).symm))

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
