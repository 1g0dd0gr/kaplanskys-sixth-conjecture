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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocIdentity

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
variable {ι : Type} {d : ι → ℕ} {P Q : Plan d n}
    {T : ∀ i, Tree (d i)} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S]
    {U : ∀ i, Tree (d i)} [Finite ι] [∀ i, Fact (2 ≤ d i)] [Fact (2 ≤ n)] [NeZero r]
open LeanK6.Divisibility.RootAlgebra.Frame

namespace Same

def iso (e : P.Same Q) (x : ∀ i, Frame (T i) r R) : Transport (P.frame x) (Q.frame x) := by
  have h : (P.frame x).base.Common (Q.frame x).base := by
    rw [frame_base,frame_base]
    exact e.common _
  refine identify (e.tree T) h ?_ ?_
  · intro k b
    rw [frame_section,frame_section]
    exact e.scalar T _ k b
  · intro k b
    have u : h.weight Fact.out k = (e.common (fun i => (x i).base)).weight Fact.out k := by
      congr 1 <;> exact frame_base _ _
    simp only [frame_coeff,u,e.adjust_eq _ k b,e.slots T _ k b,mul_assoc]

theorem iso_scale (e : P.Same Q) (x : ∀ i, Frame (T i) r R) (k : Index n)
    (h : Live (P.tree T) k) : (e.iso x).scale k = 1 :=
  multiplier_live _ _ (e.tree T) _ h

theorem iso_refl (P : Plan d n) (x : ∀ i, Frame (T i) r R) :
    (Same.refl P).iso x = Transport.id (P.frame x) :=
  ext_live fun k b _ => (Same.refl P).iso_scale x k b

theorem iso_trans {V : Plan d n} (e : P.Same Q) (a : Q.Same V) (x : ∀ i, Frame (T i) r R) :
    (e.iso x).join (a.iso x) = (e.trans a).iso x := by
  refine ext_live fun k b _ => ?_
  simp only [Transport.join,e.iso_scale x k b,a.iso_scale x k ((live_iff (e.tree T) _).mp b),
    one_mul,(e.trans a).iso_scale x k b]

theorem iso_push (e : P.Same Q) (x : ∀ i, Frame (T i) r R) (φ : R →ₐ[ℂ] S) :
    (Transport.push φ (e.iso x)).cast (P.frame_push x φ.toRingHom)
      (Q.frame_push x φ.toRingHom) = e.iso (fun i => (x i).push φ.toRingHom) := by
  refine ext_live fun k b _ => ?_
  simp only [Transport.scale_cast,Transport.push,e.iso_scale x k b,map_one,e.iso_scale _ k b]

theorem natural (e : P.Same Q) {x : ∀ i, Frame (T i) r R}
    {y : ∀ i, Frame (U i) r R} (f : ∀ i, Transport (x i) (y i)) :
    (P.arrow f).join (e.iso y) = (e.iso x).join (Q.arrow f) := by
  refine ext_live fun k b c => ?_
  have a := (live_iff (e.tree U) k).mpr c
  simp only [Transport.join,e.iso_scale x k b,e.iso_scale y k a,mul_one,one_mul,arrow_scale]
  exact e.slots T _ k b

end Same

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
