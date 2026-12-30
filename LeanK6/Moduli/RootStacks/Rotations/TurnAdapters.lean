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

public import LeanK6.Moduli.RootStacks.Rotations.TurnRotate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

variable {C D : Tree 3} [NeZero r] {x y : Stable 3 r} {p q : ArrayAt 3 ℂˣ}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

def orientation (r : ℕ) [NeZero r] : ArrayAt 3 ℂˣ :=
  fun i j => Units.mk0 (orientationRoot r i j) (orientation_ne r i j)

omit [NeZero r] in
theorem root_rate {a b i j : Fin 3} (ne : i.rev ≠ a.rev)
    (v : x.val a.rev i.rev b.rev ≠ OnePoint.infty)
    (u : x.val i.rev j.rev a.rev ≠ OnePoint.infty) :
    rootRate (mirror x) a b i j = rootRate x a.rev b.rev i.rev j.rev := by
  rw [rate_product (fun q => ne (congrArg Fin.rev q)) v u]
  exact (rate_product ne v u).symm

theorem rate_rev {A B : Distance 3}
    (s : (revDist A).Inside (revDist B) (forget x)) :
    rootRate (mirror x) B.a B.b A.a A.b = rootRate x B.a.rev B.b.rev A.a.rev A.b.rev := by
  rcases s.reduction with ⟨ne,v,u⟩|⟨ne,v,u⟩
  · exact root_rate ne v u
  rw [rate_flip,rate_flip x]
  exact root_rate ne v u

theorem quotient_rev {A B : Distance 3}
    (s : (revDist A).Inside (revDist B) (forget x)) :
    A.quotientRoot B (mirror x) =
      (↑((atDist (orientation r) A / atDist (orientation r) (revDist A)) /
          (atDist (orientation r) B / atDist (orientation r) (revDist B))) : ℂ) *
        (revDist A).quotientRoot (revDist B) x := by
  rw [Distance.quotientRoot,rate_rev s,Distance.quotientRoot,div_div_div_comm,← mul_assoc]
  apply congrArg (· * rootRate x B.a.rev B.b.rev A.a.rev A.b.rev)
  change (↑(atDist (orientation r) A) : ℂ) / ↑(atDist (orientation r) B) = _
  rw [← Units.val_div_eq_div_val]
  change _ = _ * ((↑(atDist (orientation r) (revDist A))) / (↑(atDist (orientation r) (revDist B))) : ℂ)
  rw [← Units.val_div_eq_div_val,← Units.val_mul,div_mul_cancel]

theorem flipped (h : x ∈ C.vicinity) (u : Adapted C x p) :
    Adapted (flipTree C) (mirror x) (rotateArray (orientation r) p) := by
  intro A B e
  have d : (revDist A).Same (revDist B) C.classOf := by
    rw [Distance.Same,distance_locus,distance_locus,e]
  rw [rotate_edge,rotate_edge,mul_div_mul_comm,div_div_div_cancel_right,Units.val_mul,u d,
    quotient_rev (same_everywhere d (mem_locus.mpr h)).le]

theorem uniform_div (u : Adapted C x p) (v : Adapted C x q) : Uniform C (p / q) := by
  intro A B e
  apply div_eq_one.mp
  change atDist p A / atDist q A / (atDist p B / atDist q B) = 1
  rw [div_div_div_comm,div_eq_one]
  exact Units.ext ((u e).trans (v e).symm)

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
