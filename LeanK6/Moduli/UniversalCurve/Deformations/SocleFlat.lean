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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RelativeSpec

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered


namespace Models

open AlgebraicGeometry TensorProduct

namespace Socle

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R]
variable (r : R) (hr : r ≠ 0) (h : ∀ a : R, a ≠ 0 → a ∣ r)

include hr h

theorem annihilator (a : R) : r * a = 0 ↔ a ∈ IsLocalRing.maximalIdeal R := by
  constructor
  · intro e
    exact fun ha : IsUnit a => hr (ha.mul_left_eq_zero.mp e)
  intro ha
  by_contra n
  obtain ⟨c,e⟩ := h _ n
  have k := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (a*c)
    (fun u => ha (IsUnit.mul_iff.mp u).1)
  apply hr
  apply k.mul_left_eq_zero.mp
  rw [mul_sub,mul_one,← mul_assoc,← e,sub_self]

theorem base_change [Algebra R S] [Module.Flat R S] (z : S) :
    algebraMap R S r * z = 0 ↔ z ∈ (IsLocalRing.maximalIdeal R).map (algebraMap R S) := by
  let g := LinearMap.mulLeft R r
  have e : Function.Exact (IsLocalRing.maximalIdeal R).subtype g := by
    intro a
    rw [show g a = r*a from rfl,annihilator r hr h]
    exact ⟨fun l => ⟨⟨a,l⟩,rfl⟩,fun ⟨b,k⟩ => k ▸ b.property⟩
  have k := LinearMap.exact_iff.mp (Module.Flat.rTensor_exact S e)
  rw [← Submodule.restrictScalars_mem R,← Ideal.smul_top_eq_map,
    ← Submodule.map_range_rTensor_subtype_lid,← k,Submodule.mem_map_equiv,
    LinearMap.mem_ker,lid_symm_apply,LinearMap.rTensor_tmul]
  rw [← (TensorProduct.lid R S).injective.eq_iff
    (a:=g 1 ⊗ₜ[R] z) (b:=0),lid_tmul,map_zero]
  rw [show g 1 = r from mul_one _,Algebra.smul_def]

end Socle

theorem socle_flat {X Y : Site} [IsLocalRing X.unop]
    (r : X.unop) (hr : r ≠ 0) (h : ∀ a : X.unop, a ≠ 0 → a ∣ r)
    (f : Y ⟶ X) (hf : Flat (send f).left) (z : Y.unop) :
    f.unop.hom r * z = 0 ↔ z ∈ (IsLocalRing.maximalIdeal X.unop).map f.unop.hom.toRingHom := by
  let := f.unop.hom.toRingHom.toAlgebra
  have : Module.Flat X.unop Y.unop := by
    apply RingHom.flat_algebraMap_iff.mp
    exact (Flat.SpecMap_iff (f:=CommRingCat.ofHom f.unop.hom.toRingHom)).mp hf
  exact Socle.base_change r hr h z

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
