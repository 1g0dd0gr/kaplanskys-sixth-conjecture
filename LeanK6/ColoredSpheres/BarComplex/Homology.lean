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

public import LeanK6.ColoredSpheres.BarComplex.Contraction
public import LeanK6.ColoredSpheres.BarComplex.Insertion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
# Hochschild comparison for a finite free separable extension

The augmented two-sided bar complexes are tensored with the regular bimodule. Its
right action uses the interchange of the two end factors.
-/
noncomputable section
open Module TensorProduct LinearMap
namespace LeanK6.ColoredSpheres.Bar
universe u v
variable {k : Type u} {R B : Type v} [Field k] [CommRing R] [Ring B]
  [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

variable (k B) in
def swapEnd : (B ⊗[k] Bᵐᵒᵖ) →ₗ[k] B ⊗[k] Bᵐᵒᵖ :=
  (TensorProduct.map (MulOpposite.opLinearEquiv k).symm.toLinearMap
    (MulOpposite.opLinearEquiv k).toLinearMap).comp (TensorProduct.comm k B Bᵐᵒᵖ).toLinearMap

theorem swapEnd_tmul (a : B) (b : Bᵐᵒᵖ) :
    swapEnd k B (a ⊗ₜ[k] b) = b.unop ⊗ₜ[k] MulOpposite.op a := by
  rw [swapEnd,LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.comm_tmul,
    TensorProduct.map_tmul]
  rfl

theorem swapEnd_mul (x y : B ⊗[k] Bᵐᵒᵖ) :
    swapEnd k B (x*y) = swapEnd k B y * swapEnd k B x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [add_mul,map_add,map_add,mul_add,hx,hy]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [mul_add,map_add,map_add,add_mul,hx,hy]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,swapEnd_tmul,swapEnd_tmul,swapEnd_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      rfl

variable (k B) in
def opp : (B ⊗[k] Bᵐᵒᵖ)ᵐᵒᵖ →+* B ⊗[k] Bᵐᵒᵖ where
  toFun t := swapEnd k B t.unop
  map_add' _ _ := map_add _ _ _
  map_mul' _ _ := swapEnd_mul _ _
  map_zero' := map_zero _
  map_one' := swapEnd_tmul _ _

/-- The regular bimodule as right module for the enveloping algebra. -/
scoped instance coeff : Module (B ⊗[k] Bᵐᵒᵖ)ᵐᵒᵖ B :=
  Module.compHom B ((regular k B).action.toRingHom.comp (opp k B))

theorem coeff_act (a b x : B) :
    MulOpposite.op (a ⊗ₜ[k] MulOpposite.op b) • x = b * (x*a) := by
  change (regular k B).action (swapEnd k B (a ⊗ₜ[k] MulOpposite.op b)) x = _
  rw [swapEnd_tmul]
  exact (regular k B).act b (MulOpposite.op a) x

variable (k) in
theorem local_cycles {ι : Type*} [Fintype ι] (e : Basis ι R B) (s : SplitMul R B)
    (n : ℕ) {x : Tens k (B ⊗[k] Bᵐᵒᵖ) B (Word k B (n+1))}
    (hx : tens k B (differential k B n) x = 0) :
    ∃ y : Tens k (B ⊗[k] Bᵐᵒᵖ) B (RelWord k R B (n+1)), tens k B (relD k R B n) y = 0 ∧
      x - tens k B (insertion k R B (n+1)) y ∈ range (tens k B (differential k B (n+1))) :=
  cycleLift k B (relD k R B) (differential k B) (insertion k R B) (rel_onto k R B)
    (exact_relative k e) (exact_term k B) (insertion_chain k R B) (insertion_split k s) n hx


section Classes

variable (k R B)
abbrev sourceCycles (n : ℕ) := ker (tens k B (relD k R B n))
abbrev targetCycles (n : ℕ) := ker (tens k B (differential k B n))

def sourceBound (n : ℕ) : Submodule k (sourceCycles k R B n) :=
  (range (tens k B (relD k R B (n+1)))).comap (sourceCycles k R B n).subtype

def targetBound (n : ℕ) : Submodule k (targetCycles k B n) :=
  (range (tens k B (differential k B (n+1)))).comap (targetCycles k B n).subtype

def cycles (n : ℕ) : sourceCycles k R B n →ₗ[k] targetCycles k B n :=
  ((tens k B (insertion k R B (n+1))).comp (sourceCycles k R B n).subtype).codRestrict _ (by
    intro x
    have hx : tens k B (relD k R B n) x.val = 0 := x.property
    rw [mem_ker,comp_apply,Submodule.subtype_apply,← comp_apply,← tens_comp,insertion_chain,
      tens_comp,comp_apply,hx,map_zero])

/-- Central insertion on homology. At n≥1 these are the usual
homology modules, written with their cycles and boundaries. -/
def hhMap (n : ℕ) : ((sourceCycles k R B n) ⧸ sourceBound k R B n) →ₗ[k]
    ((targetCycles k B n) ⧸ targetBound k B n) :=
  (sourceBound k R B n).mapQ (targetBound k B n) (cycles k R B n) (by
    intro x hx
    change x.val ∈ range (tens k B (relD k R B (n+1))) at hx
    obtain ⟨y,hy⟩ := hx
    change tens k B (insertion k R B (n+1)) x.val ∈
      range (tens k B (differential k B (n+1)))
    refine ⟨tens k B (insertion k R B (n+2)) y,?_⟩
    rw [← comp_apply,← tens_comp,insertion_chain,tens_comp,comp_apply,hy])

variable {R B} in
theorem hh_surj {ι : Type*} [Fintype ι] (e : Basis ι R B) (s : SplitMul R B) (n : ℕ) :
    Function.Surjective (hhMap k R B n) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨y,hy,he⟩ := local_cycles k e s n (x := x.val) x.property
    refine ⟨Submodule.Quotient.mk (⟨y,hy⟩ : sourceCycles k R B n),?_⟩
    rw [hhMap,Submodule.mapQ_apply]
    exact ((Submodule.Quotient.eq (targetBound k B n)).mpr he).symm

end Classes
end LeanK6.ColoredSpheres.Bar

