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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocFrame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]


namespace Plan
open LeanK6.Divisibility.RootAlgebra.Frame
variable {U : Tree m} {R : Type} [CommRing R] [Algebra ℂ R]
  [Fact (2 ≤ m)] [NeZero r] {x : Frame T r R} {y : Frame U r R}

omit [Fact (2 ≤ m)] [Algebra ℂ R] in
theorem isUnit_off (x : Frame T r R) {k : Index m} (b : ¬ Live T k) :
    IsUnit (x.sectionVal k) := by
  rcases k with i|V
  · exact False.elim (b trivial)
  · exact x.off_unit V b

theorem ext_live {f g : Transport x y}
    (e : ∀ k, Live T k → Live U k → f.scale k = g.scale k) : f = g := by
  refine Transport.ext fun k => ?_
  by_cases h : Live T k ∧ Live U k
  · exact e k h.1 h.2
  have b : IsUnit (y.sectionVal k) := by
    by_cases u : Live U k
    · have n := isUnit_off x (k := k) (fun p => h ⟨p,u⟩)
      rw [← f.sections] at n
      exact isUnit_of_mul_isUnit_right n
    · exact isUnit_off y u
  exact Units.ext (b.mul_right_cancel ((f.sections k).trans (g.sections k).symm))

omit [Fact (2 ≤ m)] [Algebra ℂ R] in
def multiplier (x : Frame T r R) (y : Frame U r R) (e : T.classOf = U.classOf)
    (k : Index m) : Rˣ :=
  if b : Live T k then 1 else
    (isUnit_off x b).unit / (isUnit_off y (mt (live_iff e k).mpr b)).unit

omit [Fact (2 ≤ m)] [Algebra ℂ R] in
theorem multiplier_live (x : Frame T r R) (y : Frame U r R) (e : T.classOf = U.classOf)
    (k : Index m) (b : Live T k) : multiplier x y e k = 1 := dite_eq_left b

omit [Fact (2 ≤ m)] [Algebra ℂ R] in
theorem multiplier_section (e : T.classOf = U.classOf)
    (s : ∀ k, Live T k → x.sectionVal k = y.sectionVal k) (k : Index m) :
    (multiplier x y e k : R) * y.sectionVal k = x.sectionVal k := by
  by_cases b : Live T k
  · rw [multiplier_live x y e _ b,Units.val_one,one_mul,s k b]
  rw [multiplier,dite_eq_right b]
  exact congrArg Units.val (div_mul_cancel (isUnit_off x b).unit
    (isUnit_off y (mt (live_iff e k).mpr b)).unit)

def identify (e : T.classOf = U.classOf) (h : x.base.Common y.base)
    (s : ∀ k, Live T k → x.sectionVal k = y.sectionVal k)
    (c : ∀ k, Live T k → x.coeff k = h.weight Fact.out k * y.coeff k) :
    Transport x y where
  base := h
  scale := multiplier x y e
  sections := multiplier_section e s
  linear k := by
    by_cases b : Live T k
    · rw [multiplier_live x y e _ b,one_pow,mul_one,c k b]
    apply Units.ext
    apply ((isUnit_off y (mt (live_iff e k).mpr b)).pow r).mul_right_cancel
    rw [Units.val_mul,Units.val_pow_eq_pow_val,mul_assoc,← mul_pow,multiplier_section e s,
      x.power,Units.val_mul,mul_assoc,y.power,h.weight_section]

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
