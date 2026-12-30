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

public import LeanK6.Rigidity.BoundaryArcs.BranchSlice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open SNC

namespace Branch
set_option linter.unusedSectionVars false

variable {M : Type} [Fintype M] [Nonempty M] {X Y F : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {j : C(X,Y)}
  (P : Patch M F j) (i : M)

theorem open_part :
    ∃ U : Set Y, IsOpen U ∧ general P i = divisor P i ∩ U := by
  let V : Set (Poly M false × F) := {z | ∀ k,k ≠ i → (z.1 k).val ≠ 0}
  have op : IsOpen V := by
    have e : V = ⋂ k : {k // k ≠ i}, {z | (z.1 k.val).val ≠ 0} := by
      ext z
      change (∀ k, k ≠ i → (z.1 k).val ≠ 0) ↔ _
      rw [Set.mem_iInter]
      exact ⟨fun h k => h k.val k.property,fun h k hk => h ⟨k,hk⟩⟩
    rw [e]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun (continuous_subtypeVal.comp
        ((continuous_apply k.val).comp continuous_fst)) continuous_const
  exact ⟨P.whole '' V,P.full.isOpenMap V op,Set.image_inter P.full.injective⟩

def retract (i : M) : C(Poly M false × F, Poly M false × F) :=
  ⟨fun z => (fun k => if k=i then origin else z.1 k,z.2),
    (continuous_pi fun k => by
      by_cases h : k=i
      · simp only [h,ite_eq_left]; exact continuous_const
      · simp only [h]; exact (continuous_apply k).comp continuous_fst).prodMk
      continuous_snd⟩

theorem retract_eq (z : Poly M false × F) (h : (z.1 i).val = 0) :
    retract i z = z := by
  refine Prod.ext ?_ rfl
  funext k
  change (if k=i then origin else z.1 k) = z.1 k
  by_cases hk : k=i
  · subst k
    exact (ite_eq_left rfl).trans (Subtype.ext h.symm)
  · exact ite_eq_right hk

theorem retract_mem (z : Poly M false × F) (h : P.whole z ∈ Set.range j) :
    P.whole (retract i z) ∈ general P i := by
  rw [on_general]
  refine ⟨?_,fun k hk => ?_⟩
  · change (if i=i then origin else z.1 i).val = 0
    rw [ite_eq_left rfl]
    rfl
  · change (if k=i then origin else z.1 k).val ≠ 0
    rw [ite_eq_right hk]
    exact (interior P z).mp h k

theorem dense_part (d : DenseRange j) : divisor P i ⊆ closure (general P i) := by
  rintro _ ⟨z,hz,rfl⟩
  have h : Dense (P.whole ⁻¹' Set.range j) :=
    Dense.preimage (show Dense (Set.range j) from d) P.full.isOpenMap
  have a := mem_closure_image (P.whole.comp (retract i)).continuous.continuousAt (h z)
  have u : (P.whole.comp (retract i)) '' (P.whole ⁻¹' Set.range j) ⊆ general P i := by
    rintro _ ⟨w,hw,rfl⟩
    exact retract_mem P i w hw
  have b := closure_mono u a
  rwa [ContinuousMap.comp_apply,retract_eq i z hz] at b

structure Stratum (P : Patch M F j) (i : M) (U : Set Y) : Prop where
  relative : ∃ V : Set Y, IsOpen V ∧ U = divisor P i ∩ V
  dense : divisor P i ⊆ closure U
  away : ∀ k, k ≠ i → Disjoint U (divisor P k)
  points : ∀ y, y ∈ U ↔ ∃ z : Poly M true × F, P.whole (fill z i origin) = y
  support : Set.range P.whole ∩ (Set.range j)ᶜ = ⋃ k, divisor P k

theorem stratum (d : DenseRange j) : Stratum P i (general P i) := by
  refine ⟨open_part P i,dense_part P i d,disjoint P i,?_,boundary P⟩
  intro y
  refine ⟨coordinates P i,?_⟩
  rintro ⟨z,rfl⟩
  exact general_center P i z

end Branch

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
