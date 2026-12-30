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

public import LeanK6.Moduli.Stacks.Linearization.ClosedHermitianForm
public import LeanK6.Moduli.Stacks.Linearization.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Linearization
open Filter Topology Metric Set
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type} [Group G] {s : Germ G E} {a : E → E →L[ℂ] E}

def Frame.toChart (f : Frame s a) : Chart a where
  forward := f.forward
  backward := f.backward
  metric := f.metric
  normal := f.normal
  forward_zero := f.forward_zero
  backward_zero := f.backward_zero
  forward_hol := f.forward_hol
  backward_hol := f.backward_hol
  forward_near := f.forward_near
  backward_near := f.backward_near
  left := f.left
  right := f.right
  push := f.push
  pull := f.pull

namespace Chart

variable (u : Chart a)

def innerOK (x : E) := ContDiffAt ℂ ∞ u.backward x ∧ u.forward (u.backward x) = x ∧
  a (u.backward x) = transform (fderiv ℂ u.backward x) (u.metric x)

abbrev innerSet := interior {x | u.innerOK x}

theorem inner {x : E} (h : x ∈ u.innerSet) : u.innerOK x := interior_subset h

def outerOK (x : E) := ContDiffAt ℂ ∞ u.forward x ∧ u.backward (u.forward x) = x ∧
  u.metric (u.forward x) = transform (fderiv ℂ u.forward x) (a x)

abbrev outerSet := interior {x | u.outerOK x}

theorem outer {x : E} (h : x ∈ u.outerSet) : u.outerOK x := interior_subset h

theorem continuous_inner : ContinuousOn u.backward u.innerSet :=
  fun _ h => (u.inner h).1.continuousAt.continuousWithinAt

theorem continuous_outer : ContinuousOn u.forward u.outerSet :=
  fun _ h => (u.outer h).1.continuousAt.continuousWithinAt

def change : OpenPartialHomeomorph E E where
  toFun := u.backward
  invFun := u.forward
  source := u.innerSet ∩ u.backward ⁻¹' u.outerSet
  target := u.outerSet ∩ u.forward ⁻¹' u.innerSet
  map_source' := fun x h => ⟨h.2,show u.forward (u.backward x) ∈ u.innerSet from
    (u.inner h.1).2.1.symm ▸ h.1⟩
  map_target' := fun x h => ⟨h.2,show u.backward (u.forward x) ∈ u.outerSet from
    (u.outer h.1).2.1.symm ▸ h.1⟩
  left_inv' := fun _ h => (u.inner h.1).2.1
  right_inv' := fun _ h => (u.outer h.1).2.1
  continuousOn_toFun := u.continuous_inner.mono inter_subset_left
  continuousOn_invFun := u.continuous_outer.mono inter_subset_left
  open_source := u.continuous_inner.isOpen_inter_preimage isOpen_interior isOpen_interior
  open_target := u.continuous_outer.isOpen_inter_preimage isOpen_interior isOpen_interior

theorem change_zero : 0 ∈ u.change.source := by
  refine ⟨mem_interior_iff_mem_nhds.mpr (u.backward_near.and (u.right.and u.pull)),?_⟩
  change u.backward 0 ∈ u.outerSet
  rw [u.backward_zero]
  exact mem_interior_iff_mem_nhds.mpr (u.forward_near.and (u.left.and u.push))

end Chart

end LeanK6.Divisibility.Linearization
end
