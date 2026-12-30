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

public import LeanK6.Moduli.RootStacks.Equations.SewMark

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

open Pivot Orbifold
variable {T U : Tree m} {V : T.Node} {W : U.Node} {P : Cut m} [NeZero r]

theorem active (e : P.val = V.val.val) : ∃ h : P.val ∈ T.vertices, P.strand h = V :=
  ⟨e.symm ▸ V.val.property,Subtype.ext (Subtype.ext e)⟩

theorem section_node {x : Stable m r} (hx : x ∈ T.vicinity) (e : P.val = V.val.val) :
    localRoot T x (.inr P) = (axis V).low.quotientRoot (axis V).high x := by
  obtain ⟨a,p⟩ := active e
  subst V
  simp only [localRoot,Sum.elim_inr,Cut.sectionRoot,dite_eq_left a]
  exact (axis (P.strand a)).formula hx

theorem section_off (x : Stable m r) (a : P.val ∉ T.vertices) :
    localRoot T x (.inr P) = 1 := dite_eq_right a

theorem ratio_inverse {A B : Distance m} {x : Stable m r} (h : A.Same B (forget x)) :
    B.quotientRoot A x = (A.quotientRoot B x)⁻¹ :=
  inv_eq_of_mul_eq_one_right ((Distance.chain h.le h.symm.le).trans (Distance.unit _ _)) |>.symm

theorem scale_node (hm : 2 ≤ m) {x : Stable m r} (hx : x ∈ T.vicinity) (hy : x ∈ U.vicinity)
    (g : Gauge m r) (l : P.val = V.val.val) (d : P.val = W.val.val) :
    scale hm T U x g (.inr P) =
      ray (axis V).low (axis W).low x g / ray (axis V).high (axis W).high x g := by
  obtain ⟨a,p⟩ := active l
  obtain ⟨b,q⟩ := active d
  have e := (axis V).high_agree (axis W) (l.symm.trans d) (mem_locus.mpr hx) (mem_locus.mpr hy)
  subst V W
  simp only [scale,rescale,weightAt,Sum.elim_inr,Cut.transitionRoot,Cut.factor,
    dite_eq_left a,dite_eq_left b,Axis.changeRoot,Axis.multiplier,phase_div,ray]
  rw [ratio_inverse e,mul_div_mul_comm,div_eq_mul_inv,div_eq_mul_inv]

theorem node_motion {p : Focus n m} {V' : G.Node} {G' : Tree n} {W' : G'.Node}
    (ul : Pivot p T (axis V').low (axis V).low) (uh : Pivot p T (axis V').high (axis V).high)
    (vl : Pivot p U (axis W').low (axis W).low) (vh : Pivot p U (axis W').high (axis W).high)
    {Q : Cut n} {hm : 2 ≤ m} {hn : 2 ≤ n} {x x' : Stable m r} {z : Stable n r}
    (a : p.Aligned z x) (b : x ∈ T.vicinity) (d : x' ∈ U.vicinity)
    (hz : z ∈ G.vicinity) (hz' : z ∈ G'.vicinity)
    {g : Gauge m r} {w : Gauge n r} {c : Phase r}
    (t : p.Balanced w g c) (e : rotate g x' = x)
    (l : P.val = V.val.val) (q : P.val = W.val.val)
    (l' : Q.val = V'.val.val) (q' : Q.val = W'.val.val) :
    scale hn G G' z w (.inr Q) * (vl.root x' / vh.root x') =
      (ul.root x / uh.root x) * scale hm T U x g (.inr P) := by
  have dx := RootCurve.belongs d e
  have s := (axis V).low_agree (axis W) (l.symm.trans q) (mem_locus.mpr b) (mem_locus.mpr dx)
  have r := (axis V).high_agree (axis W) (l.symm.trans q) (mem_locus.mpr b) (mem_locus.mpr dx)
  rw [scale_node hn hz hz' w l' q',scale_node hm b dx g l q,
    div_mul_div_comm,ul.motion vl a b d s.le t e,uh.motion vh a b d r.le t e,
    div_mul_div_comm]
  rw [mul_assoc c.val.val,mul_assoc c.val.val,mul_div_mul_left _ _ c.val.ne_zero]

theorem node_section {p : Focus n m} {V' : G.Node}
    (ul : Pivot p T (axis V').low (axis V).low) (uh : Pivot p T (axis V').high (axis V).high)
    {Q : Cut n} {x : Stable m r} {z : Stable n r}
    (a : p.Aligned z x) (b : x ∈ T.vicinity) (hz : z ∈ G.vicinity)
    (l : P.val = V.val.val) (l' : Q.val = V'.val.val) :
    localRoot G z (.inr Q) = ul.root x / uh.root x * localRoot T x (.inr P) := by
  rw [section_node hz l',section_node b l,div_mul_eq_mul_div]
  exact (eq_div_iff (uh.ne b)).mpr (ul.chain uh a b b ((axis V).nested (mem_locus.mpr b)))

end Sew

end LeanK6.Divisibility.RootAlgebra
end
