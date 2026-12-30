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

public import LeanK6.Moduli.Stacks.Uniformization.Residual

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Uniformization
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology Metric
open scoped Classical unitInterval ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {o x y z : A.Orb} {b : B.Orb}

open Elliptic
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

namespace Normal
variable (D : Normal A)

@[instance_reducible]
def top (o : A.Orb) : TopologicalSpace (Sheet o) :=
  ⨆ p : Based o, TopologicalSpace.coinduced
    ((D.domain p.target).domRestrict (D.axis p.path)) inferInstance

theorem continuous (p : o ⟶ x) :
    letI := D.top o
    ContinuousOn (D.axis p) (D.domain x) := by
  let _ := D.top o
  rw [continuousOn_iff_continuous_domRestrict,continuous_def]
  intro U h
  exact isOpen_coinduced.mp (isOpen_iSup_iff.mp h (⟨x,p⟩ : Based o))

theorem opened {U : Set (Sheet o)} :
    IsOpen[D.top o] U ↔ ∀ p : Based o,
      IsOpen (D.domain p.target ∩ (D.axis p.path ⁻¹' U)) := by
  let _ := D.top o
  constructor
  · intro h p
    exact (continuousOn_open_iff isOpen_ball).mp (D.continuous p.path) _ h
  intro h
  apply isOpen_iSup_iff.mpr
  intro p
  apply isOpen_coinduced.mpr
  have e : ((D.domain p.target).domRestrict (D.axis p.path)) ⁻¹' U =
      (Subtype.val : D.domain p.target → D.E) ⁻¹'
        (D.domain p.target ∩ D.axis p.path ⁻¹' U) := by
    ext z
    exact ⟨fun a => ⟨z.property,a⟩,fun a => a.2⟩
  rw [e]
  exact (h p).preimage continuous_subtypeVal

theorem image (p : o ⟶ x) (U : Set D.E) (s : U ⊆ D.domain x) (h : IsOpen U) :
    IsOpen[D.top o] (D.axis p '' U) := by
  rw [D.opened]
  rintro ⟨y,q⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨hv,u,hu,e⟩
  obtain ⟨φ,N,op,hv',sub,hφ,sm,_,w,_⟩ := D.overlap (s hu) hv e
  have k := sm.continuousOn.continuousAt (op.mem_nhds hv')
  filter_upwards [op.mem_nhds hv', k.preimage_mem_nhds (h.mem_nhds (hφ.symm ▸ hu))]
    with z hz hz'
  exact ⟨sub hz,φ z,hz',(w z hz).symm⟩

def patch (p : o ⟶ x) : Set (Sheet o) := D.axis p '' D.domain x

theorem open_patch (p : o ⟶ x) : IsOpen[D.top o] (D.patch p) :=
  D.image p _ Subset.rfl isOpen_ball

theorem in_patch (p : o ⟶ x) : arrive p ∈ D.patch p := ⟨0,D.zero x,D.axis_zero p⟩

theorem move_patch (p : o ⟶ x) (g : o ⟶ o) {u : Sheet o} (h : u ∈ D.patch p) :
    g • u ∈ D.patch (g ≫ p) := by
  obtain ⟨z,k,rfl⟩ := h
  exact ⟨z,k,(D.shift p g z).symm⟩

theorem meet {p q : o ⟶ x} {u : Sheet o} (h : u ∈ D.patch p) (k : u ∈ D.patch q) :
    arrive p = arrive q := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,j⟩ := k
  exact D.centre_of_overlap hz hw j.symm

end Normal

end LeanK6.Divisibility.Uniformization
end

