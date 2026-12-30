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

public import LeanK6.SphereIntegrality.Arithmetic.LocalSections
public import LeanK6.SphereIntegrality.Arithmetic.AffineAction
public import LeanK6.Rigidity.Cohomology.Extension.SheafEdge
public import LeanK6.Rigidity.Cohomology.Geometry.MerAccess
public import LeanK6.Rigidity.Cohomology.Sphere.SNCAtlasRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Extending a cocycle locally over a simple normal crossing chart

The tangential factor is simply connected. Finiteness of each affine
meridian therefore gives a finite joint action on the chart. Averaging
constructs the primitive needed for the degree-one comparison.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Atlas Geo Geo.SNC Topology Set
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 165000

variable {X Y I K V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Field K] [CharZero K] [AddCommGroup V] [Module K V] {o : X}

theorem small_loops (U : Realize.Neighborhoods X) : SmallLoops X := by
  intro x
  obtain ⟨i,hi⟩ := U.covers x
  refine ⟨U.U i,U.op i,hi,U.pathConnected i,fun z q => ?_⟩
  exact U.ambientHom i q (Path.refl z)

variable [PathConnectedSpace X] (P : Period K (FundamentalGroup X o) V)

theorem punctured_chart {J : Type} [Fintype J] [DecidableEq J]
    {F : Type*} [TopologicalSpace F] [SimplyConnectedSpace F]
    (f : C(Poly J true × F,X)) (e : IsOpenEmbedding f) (z : F)
    (tor : ∀ i, IsOfFinOrder
      (action P (externalMeridian J z f (stem o (f (middle J,z))) i))) :
    ∃ s, Primitive (stem o) P (Set.range f) s := by
  let x := (middle J,z)
  let a := stem o (f x)
  let ι := (PointCollisions.back a).toMonoidHom.comp (Geo.push f.continuous x)
  have eq (q : Path x x) : ι (PathClasses.loop q) = loop (stem o) (q.map f.continuous) := by
    change PointCollisions.back a (Geo.push f.continuous x (PathClasses.loop q)) = _
    rw [Geo.push_loop,PointCollisions.back_loop]
    rfl
  have fin : (Set.range ((action P).comp ι)).Finite := by
    apply tangent_finite_of_monodromy
    intro i
    rw [MonoidHom.comp_apply,eq]
    exact tor i
  obtain ⟨v,hv⟩ := fixed_of_finite P ι fin
  letI := poly_path J
  letI := path_product (X := Poly J true) (Z := F)
  apply primitive_in_chart (stem o) P f e x v
  intro q
  rw [← eq]
  exact hv _

variable {d : ℕ} {j : C(X,Y)} (A : Boundary j d)

def FiniteMeridians : Prop :=
  ∀ y, letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
    ∀ i, IsOfFinOrder (action P (externalMeridian _ 0 (A.patch y).part
      (stem o ((A.patch y).part (middle _,0))) i))

theorem boundary_primitive (tor : FiniteMeridians P A) (y : ↥((Set.range j)ᶜ)) :
    ∃ U : Set Y, IsOpen U ∧ y.val ∈ U ∧ ∃ f, Primitive (stem o) P (j ⁻¹' U) f := by
  letI : Nonempty (Fin (A.count y)) := Fin.pos_iff_nonempty.mp (A.pos y)
  let B := A.patch y
  have eq : j ⁻¹' Set.range B.whole = Set.range B.part := by
    ext x
    constructor
    · rintro ⟨z,he⟩
      obtain ⟨t,rfl⟩ := B.precise z ⟨x,he.symm⟩
      exact ⟨t,A.emb.injective ((B.square t).symm.trans he)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,B.square t⟩
  refine ⟨Set.range B.whole,B.full.isOpen_range,⟨_,A.center y⟩,?_⟩
  rw [eq]
  exact punctured_chart P B.part B.restrict 0 (tor y)

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
