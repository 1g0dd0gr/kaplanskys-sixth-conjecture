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

public import LeanK6.Algebra.Double.DoubleCoalgebra
public import LeanK6.Algebra.Splittings.Action
public import LeanK6.Algebra.Double.Generators

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Split block coordinates of the presented algebra

The actions and the three Hopf operations are expressed in a common split basis for
the tensor and dual identities.
-/
noncomputable section
namespace LeanK6.Power.Half.Double
open Module LeanK6.GroundField LeanK6.TraceBounds
open scoped TensorProduct
variable {K B ι J : Type*} [Field K] [Ring B] [Algebra K B] [Fintype ι] [Fintype J]
  {t : Table ι} {x : Slot ι → K} {T : Table J}

namespace Block
variable (u : Basis J K B)

def gens (hu : Fits u T) (P : Pair t x B) : Generators t x T where
  act i := row u (P.R i)
  co i := row u (P.A i)
  one := by simp only [← map_smul,← map_sum,P.unit,row_unit u hu]
  counital := by simp only [← map_smul,← map_sum,P.counital,row_unit u hu]
  mul i j := by simp only [row_prod u hu,P.mul,map_sum,map_smul]
  coassoc i j := by simp only [row_prod u hu,P.co,map_sum,map_smul]
  mixed i j := by simp only [row_prod u hu,← map_smul,← map_sum,P.mixed]

variable {L : Leg ι K} {D : B →ₐ[K] B ⊗[K] B} {E : B →ₐ[K] K} {S : B →ₗ[K] B} {g : ι → B}
    (M : L.Model D E S g)
local notation "ZZ" => coordinates u D.toLinearMap E.toLinearMap S

include M in
theorem eps (i : ι) : ∑ j, row u (g i) j * counit ZZ j = L.e i := by
  have e : ∑ j, row u (g i) j • u j = g i := u.sum_repr _
  have h := congrArg E e
  simp only [map_sum,map_smul,smul_eq_mul,M.eps] at h
  exact h

include M in
theorem antip (i : ι) : ∑ j, row u (g i) j • antipode ZZ j = ∑ a, L.s i a • row u (g a) := by
  have e : ∑ j, row u (g i) j • u j = g i := u.sum_repr _
  have h := congrArg (fun v => row u (S v)) e
  simp only [map_sum,map_smul,M.anti] at h
  exact h

include M in
theorem delta (i : ι) : ∑ j, row u (g i) j • comul ZZ j =
    ∑ a, ∑ c, L.d i a c • (fun s r => row u (g a) s * row u (g c) r) := by
  have e : ∑ j, row u (g i) j • u j = g i := u.sum_repr _
  funext p q
  have h := congrArg (fun v => (u.tensorProduct u).coord (p,q) (D v)) e
  simp only [map_sum,map_smul,smul_eq_mul,M.delta,Basis.coord_apply,
    Basis.tensorProduct_repr_tmul_apply] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [mul_comm (u.repr (g _) q)] at h
  exact h

set_option maxHeartbeats 600000 in
theorem tensor (hu : Fits u T) (P : Pair t x B)
    (mr : Leg.Model (baseLeg t x) D E S P.R) (ma : Leg.Model (dualLeg t x) D E S P.A) :
    (gens u hu P).TensorLaws ZZ :=
by
  constructor
  · intro i; exact eps u mr i
  · intro i; exact eps u ma i
  · intro i; exact delta u mr i
  · intro i; exact delta u ma i

end Block
end LeanK6.Power.Half.Double
