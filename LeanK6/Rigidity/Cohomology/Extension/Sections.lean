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

public import LeanK6.Rigidity.Cohomology.Extension.Edge
public import Mathlib.Data.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Local flat sections of the given atlas, before choosing any compactification. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Filter Topology Set
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable {X Y Z V I:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [AddCommGroup V] [Module ℂ V]

def sections (D:Atlas.Charts X (V≃ₗ[ℂ]V) I) (O:Set X) :
    Submodule ℂ (↥O→V) where
  carrier:={s|∃f,LocalSystems.Edge.Flat D O f ∧ ∀x:↥O, s x=f x.val}
  zero_mem':=by
    refine ⟨0,?_,fun _=>rfl⟩
    intro i x _ _
    simp
  add_mem':=by
    rintro u v ⟨f,k,m⟩ ⟨g,l,n⟩
    refine ⟨f+g,?_,fun z=>by rw [Pi.add_apply,m z,n z];rfl⟩
    intro i x h e
    filter_upwards [k i x h e,l i x h e] with y a b
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,a,b]
  smul_mem':=by
    rintro c u ⟨f,k,m⟩
    refine ⟨c•f,?_,fun z=>by rw [Pi.smul_apply,m z];rfl⟩
    intro i x h e
    filter_upwards [k i x h e] with y a
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,map_smul,a]



section
variable (D:Atlas.Charts X (V ≃ₗ[ℂ] V) I)

def withinSection {U O:Set X} (h:U⊆O) : ↥(sections D O)→ₗ[ℂ] ↥(sections D U) where
  toFun s:=⟨fun t=>s.val ⟨_,h t.property⟩,by
    obtain ⟨f,e,m⟩:=s.property
    exact ⟨f,fun i x a b=>e i x (h a) b,fun t=>m _⟩⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

end

end LeanK6.PeriodMaps.Sphere.Geo.SNC
