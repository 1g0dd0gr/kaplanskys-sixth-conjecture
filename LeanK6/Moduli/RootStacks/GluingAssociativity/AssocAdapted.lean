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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocCompare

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

variable [NeZero r]

def Adapted (T : Tree m) (x : Stable m r) (p : ArrayAt m ℂˣ) : Prop :=
  ∀ {A B : Distance m}, A.Same B T.classOf →
    (↑(atDist p A / atDist p B) : ℂ) = A.quotientRoot B x

variable {x : Stable m r} {p : ArrayAt m ℂˣ}

def reference (hx : x ∈ T.vicinity) (A : Distance m) : ℂˣ :=
  Units.mk0 (A.quotientRoot (anchorPair (forkVertex T A)) x)
    (same_everywhere (same_anchor T A) (mem_locus.mpr hx)).nonzero

theorem has_adapted (hx : x ∈ T.vicinity) : ∃ p, Adapted T x p := by
  refine ⟨array (reference hx) 1,?_⟩
  intro A B e
  rw [array_edge,array_edge,Units.val_div_eq_div_val]
  apply (div_eq_iff (reference hx B).ne_zero).mpr
  change A.quotientRoot (anchorPair (forkVertex T A)) x =
    A.quotientRoot B x * B.quotientRoot (anchorPair (forkVertex T B)) x
  rw [Distance.chain (same_everywhere e (mem_locus.mpr hx)).le
      (same_everywhere (same_anchor T B) (mem_locus.mpr hx)).le,same_vertex e]

variable {x : Stable t r} {y : Stable s r} {p : ArrayAt t ℂˣ} {q : ArrayAt s ℂˣ}

theorem Adapted.combine (h : Grafted J C D G) (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity)
    (u : Adapted C x p) (v : Adapted D y q) : Adapted G (J.graft x y) (weave J p q) := by
  intro A B e
  rcases split_pair h e with ⟨a,b,d⟩|⟨a,b,d⟩
  · rw [at_outer p q a,at_outer p q b,u d]
    exact (Focus.Aligned.ratio (outer_aligned J x y) a b (same_everywhere d (mem_locus.mpr hx)).le).symm
  rw [at_inner p q a,at_inner p q b,mul_div_mul_left_eq_div,v d]
  exact (Focus.Aligned.ratio (inner_aligned J x y) a b (same_everywhere d (mem_locus.mpr hy)).le).symm

def factor (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity) (c : GluingFactor C D) : ℂˣ :=
  Units.mk0 (c.lift x y) (c.ne hx hy)

theorem Adapted.fits (J : Join t s n a) (hx : x ∈ C.vicinity) (hy : y ∈ D.vicinity)
    (u : Adapted C x p) (v : Adapted D y q) : Fits J p q (factor hx hy) where
  inverse w := Units.ext (Units.val_inv_eq_inv_val (factor hx hy w)).symm
  divide w z := Units.ext (Units.val_div_eq_div_val (factor hx hy w) (factor hx hy z)).symm
  left a := by
    rw [at_outer p q a.visible,← div_eq_iff_eq_mul]
    exact Units.ext (u (a.same C.locus_self))
  right a := by
    rw [at_inner p q a.visible,mul_right_inj,← div_eq_iff_eq_mul]
    exact Units.ext (v (a.same D.locus_self))


variable [Fact (2 ≤ m)] {x : Stable m r} {p : ArrayAt m ℂˣ}
local notation "hm" => (Fact.out : 2 ≤ m)

theorem Adapted.signal_div (u : Adapted T x p) (e : T.classOf = T'.classOf)
    {k : Index m} (hk : Live T k) :
    (↑(signal T p k / signal T' p k) : ℂ) = rescale hm T' T x k := by
  rcases k with (_|i)|P
  · exact u (marking_agree e none)
  · rw [signal,signal,inv_div_inv,mul_div_mul_left_eq_div]
    exact u (marking_agree e (some i)).symm
  let V := P.strand (C:=T) hk
  let W := P.strand (C:=T') ((live_iff e _).mp hk)
  have l := (axis V).low_agree (axis W) rfl T.locus_self (other_locus e)
  have d := (axis V).high_agree (axis W) rfl T.locus_self (other_locus e)
  rw [signal_node p (V:=V) rfl,signal_node p (V:=W) rfl,nodeValue,nodeValue,
    div_div_div_comm,div_eq_mul_inv,inv_div,Units.val_mul,u l,u d.symm]
  simp only [rescale,Sum.elim_inr,Cut.transitionRoot,
    dite_eq_left (show P.val ∈ T.vertices from hk),
    dite_eq_left (show P.val ∈ T'.vertices from (live_iff e _).mp hk)]
  rfl

theorem compare_lifts {p' : ArrayAt m ℂˣ} {f g : Index m → ℂˣ}
    (e : T.classOf = T'.classOf) (u : Adapted T x p) (v : p = p')
    (a : Records T p f) (b : Records T' p' g) {k : Index m} (h : Live T k) :
    (↑(f k / g k) : ℂ) = rescale hm T' T x k := by
  rw [a k h,b k ((live_iff e _).mp h),← v]
  exact u.signal_div e h

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
