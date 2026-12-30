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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocCoarse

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

theorem reduction [NeZero r] (P : Plan d n) {x : ∀ i, Stable (d i) r}
    {q : ∀ i, Coarse (T i) ℂ} (g : ∀ i, forget (x i) = (q i).curve) :
    forget (P.stable x) = (P.shape q).curve := by rw [forget_eq,funext g,shape_complex]

theorem angles_power [NeZero r] (P : Plan d n) {x : ∀ i, Stable (d i) r}
    {q : ∀ i, Coarse (T i) ℂ} (g : ∀ i, forget (x i) = (q i).curve)
    (h : ∀ i, x i ∈ (T i).vicinity) (k : Index n) :
    (P.angles h k : ℂ) ^ r = (P.adjust q k : ℂ) := by
  induction P with
  | leaf i => rw [angles,adjust,Units.val_one,one_pow]
  | fork J p q' hp hq =>
    simp only [angles,adjust,weaveSlots,Units.val_mul,Role.val,mul_pow,Role.pow,hp,hq]
    exact congrArg (· * _) (GluingFactor.power _ _ _ _ _ (p.reduction g) (q'.reduction g))

theorem Same.complex_adjust [∀ i, Fact (2 ≤ d i)] [Fact (2 ≤ n)] (e : Same P Q)
    (q : ∀ i, Coarse (T i) ℂ) (u : (P.shape q).Common (Q.shape q))
    (k : Index n) (b : Live (P.tree T) k) :
    P.adjust q k = u.weight Fact.out k * Q.adjust q k := by
  choose x g using fun i => forget_surjective 1 (q i).curve
  have h : ∀ i, x i ∈ (T i).vicinity := fun i =>
    mem_locus.mp ((g i).symm ▸ (q i).curve_mem)
  have a : P.stable x ∈ (Q.tree T).vicinity := e.stable x ▸ Q.belongs h
  apply (div_eq_iff_eq_mul).mp
  apply Units.ext
  have z := e.angle_div h k b
  have p := P.angles_power g h k
  have t := Q.angles_power g h k
  have l := rescale_power Fact.out a (P.belongs h) k
  rw [pow_one] at p t l
  rw [Units.ext p,Units.ext t,l,P.reduction g,← u.weight_complex] at z
  exact z

end Plan

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
