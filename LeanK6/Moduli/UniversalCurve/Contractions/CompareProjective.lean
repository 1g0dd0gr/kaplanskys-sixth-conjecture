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

public import LeanK6.Moduli.UniversalCurve.Contractions.CompareProjectiveRadical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical
universe u

open scoped TensorProduct
variable {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B]

variable [Module.Projective R A] [Module.Projective R B]

theorem injective_of_surjective (f : A →ₗ[R] B) (s : Function.Surjective f)
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Function.Injective (f.lTensor K)) :
    Function.Injective f := by
  obtain ⟨g,eq⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  let p := LinearMap.id - g.comp f
  have hp (x : A) : f (p x) = 0 := by
    change f (x - g (f x)) = 0
    rw [map_sub,← LinearMap.comp_apply,eq,LinearMap.id_apply,sub_self]
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  apply projective_fixed_zero p (fun v y => kernel_in_jacobson f h v (hp y))
  change x - g (f x) = x
  rw [hx,map_zero,sub_zero]

theorem bijective_of_geometric (f : A →ₗ[R] B) [Module.Finite R (B ⧸ LinearMap.range f)]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Bijective (f.lTensor K)) : Function.Bijective f := by
  have k := geometric_to_fields f h
  have a := surjective_of_finite_cokernel f fun K _ _ => (k K).2
  exact ⟨injective_of_surjective f a fun K _ _ => (k K).1,a⟩

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
