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

public import LeanK6.Algebra.Double.Twist
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section

/-!
# The left-left double by generators and relations

No tensor words or representations occur in the definition. The two
copies are H and the opposite of its dual, and the mixing law is the
uncancelled left-left Yetter–Drinfeld relation. Every pair of generator families
satisfying these relations induces an algebra homomorphism from `Presented`
via `Pair.lift`. Its values on the generators are given by `Pair.liftR` and
`Pair.liftA`.
-/

noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField

variable {K H ι : Type*} [Field K] [Fintype ι] (t : Table ι) (x : Slot ι → K)

abbrev Free (K ι : Type*) [Field K] := FreeAlgebra K (ι ⊕ ι)
def rr (K : Type*) [Field K] (i : ι) := FreeAlgebra.ι K (Sum.inl i : ι ⊕ ι)
def aa (K : Type*) [Field K] (i : ι) := FreeAlgebra.ι K (Sum.inr i : ι ⊕ ι)

inductive Rel : Free K ι → Free K ι → Prop where
  | unit : Rel (∑ i, (t.unitCoeff i : K) • rr K i) 1
  | mul (i j : ι) : Rel (rr K i * rr K j) (∑ g, (t.mulCoeff i j g : K) • rr K g)
  | counit : Rel (∑ i, GroundField.counit x i • aa K i) 1
  | co (i j : ι) : Rel (aa K j * aa K i) (∑ g, comul x g i j • aa K g)
  | mixed (h r : ι) : Rel
      (∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff g c r : K)) • (aa K g * rr K a))
      (∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff a g r : K)) • (rr K c * aa K g))

abbrev Presented := RingQuot (Rel t x)

def genR (i : ι) : Presented t x := RingQuot.mkAlgHom K (Rel t x) (rr K i)
def genA (i : ι) : Presented t x := RingQuot.mkAlgHom K (Rel t x) (aa K i)

/-- The universal property on maps into any K-algebra. -/
structure Pair (B : Type*) [Ring B] [Algebra K B] where
  R : ι → B
  A : ι → B
  unit : ∑ i, (t.unitCoeff i : K) • R i = 1
  mul : ∀ i j, R i * R j = ∑ g, (t.mulCoeff i j g : K) • R g
  counital : ∑ i, counit x i • A i = 1
  co : ∀ i j, A j * A i = ∑ g, comul x g i j • A g
  mixed : ∀ h r, (∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff g c r : K)) • (A g * R a)) =
      ∑ a, ∑ c, ∑ g, (comul x h a c * (t.mulCoeff a g r : K)) • (R c * A g)

def universal : Pair t x (Presented t x) where
  R := genR t x
  A := genA t x
  unit := by
    simpa only [genR,map_sum,map_smul,map_one] using RingQuot.mkAlgHom_rel K (Rel.unit (t:=t) (x:=x))
  mul i j := by
    simpa only [genR,map_sum,map_smul,map_mul] using RingQuot.mkAlgHom_rel K (Rel.mul (t:=t) (x:=x) i j)
  counital := by
    simpa only [genA,map_sum,map_smul,map_one] using RingQuot.mkAlgHom_rel K (Rel.counit (t:=t) (x:=x))
  co i j := by
    simpa only [genA,map_sum,map_smul,map_mul] using RingQuot.mkAlgHom_rel K (Rel.co (t:=t) (x:=x) i j)
  mixed h r := by
    simpa only [genR,genA,map_sum,map_smul,map_mul] using RingQuot.mkAlgHom_rel K (Rel.mixed (t:=t) (x:=x) h r)

namespace Pair
variable {t x} {B : Type*} [Ring B] [Algebra K B] (P : Pair t x B)

def poly : Free K ι →ₐ[K] B := FreeAlgebra.lift K (Sum.elim P.R P.A)

theorem polyR (i : ι) : P.poly (rr K i) = P.R i := by
  rw [poly,rr,FreeAlgebra.lift_ι_apply]; rfl

theorem polyA (i : ι) : P.poly (aa K i) = P.A i := by
  rw [poly,aa,FreeAlgebra.lift_ι_apply]; rfl

theorem respects : ∀ ⦃a c⦄, Rel t x a c → P.poly a = P.poly c := by
  intro a c r
  cases r <;> simp only [map_sum,map_smul,map_mul,map_one,P.polyR,P.polyA]
  · exact P.unit
  · exact P.mul _ _
  · exact P.counital
  · exact P.co _ _
  · exact P.mixed _ _

def lift : Presented t x →ₐ[K] B := RingQuot.liftAlgHom K ⟨P.poly,P.respects⟩

theorem liftR (i : ι) : P.lift (genR t x i) = P.R i := by
  rw [lift,genR,RingQuot.liftAlgHom_mkAlgHom_apply,polyR]

theorem liftA (i : ι) : P.lift (genA t x i) = P.A i := by
  rw [lift,genA,RingQuot.liftAlgHom_mkAlgHom_apply,polyA]

end Pair

end LeanK6.Power.Half.Double
