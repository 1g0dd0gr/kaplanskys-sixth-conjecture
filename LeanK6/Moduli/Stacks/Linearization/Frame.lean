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

public import LeanK6.Moduli.Stacks.Linearization.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

@[simp] theorem transform_one (A : E →L[ℂ] E) : transform 1 A = A := by
  rw [transform,ContinuousLinearMap.adjoint_one]
  rfl

theorem transform_comp (L M A : E →L[ℂ] E) :
    transform (L.comp M) A = transform L (transform M A) := by
  rw [transform,ContinuousLinearMap.adjoint_comp]
  rfl

namespace Frame
variable {s : Germ G E} {a : E → E →L[ℂ] E} (f : Frame s a)

theorem backward_embedding : ∃ U ∈ 𝓝 (0 : E), IsOpen U ∧ IsOpenEmbedding (U.domRestrict f.backward) := by
  obtain ⟨u,hu,ou,zu⟩ := _root_.mem_nhds_iff.mp (f.backward_near.and f.right)
  obtain ⟨v,hv,ov,zv⟩ := _root_.mem_nhds_iff.mp (f.forward_near.and f.left)
  have c : ContinuousOn f.backward u := fun _ h => (hu h).1.continuousAt.continuousWithinAt
  have d : ContinuousOn f.forward v := fun _ h => (hv h).1.continuousAt.continuousWithinAt
  let e : OpenPartialHomeomorph E E := {
    toFun := f.backward
    invFun := f.forward
    source := u ∩ f.backward ⁻¹' v
    target := v ∩ f.forward ⁻¹' u
    map_source' := fun x h => ⟨h.2,show f.forward (f.backward x) ∈ u from
      (hu h.1).2.symm ▸ h.1⟩
    map_target' := fun x h => ⟨h.2,show f.backward (f.forward x) ∈ v from
      (hv h.1).2.symm ▸ h.1⟩
    left_inv' := fun _ h => (hu h.1).2
    right_inv' := fun _ h => (hv h.1).2
    continuousOn_toFun := c.mono Set.inter_subset_left
    continuousOn_invFun := d.mono Set.inter_subset_left
    open_source := c.isOpen_inter_preimage ou ov
    open_target := d.isOpen_inter_preimage ov ou }
  refine ⟨e.source,e.open_source.mem_nhds ?_,e.open_source,e.isOpenEmbedding_restrict⟩
  exact ⟨zu,show f.backward 0 ∈ v from f.backward_zero.symm ▸ zv⟩

end Frame

end LeanK6.Divisibility.Linearization
end

