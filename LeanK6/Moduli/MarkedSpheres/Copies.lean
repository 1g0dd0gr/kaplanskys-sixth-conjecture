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

public import LeanK6.Moduli.MarkedSpheres.Sheets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Copies

variable (Q : Type) [Group Q] (A : Cover)

def cover : Cover := Cover.prod ⟨Q,Q⟩ A

def collapse : Cover.Map (cover Q A) A where
  hom := MonoidHom.snd _ _
  map x := x.2
  equiv _ _ := rfl

def insert : Cover.Map A (cover Q A) where
  hom := MonoidHom.inr _ _
  map x := (1,x)
  equiv _ _ := Prod.ext (one_mul _).symm rfl

variable [TopologicalSpace Q] [TopologicalSpace A.space]

instance copiesTop : TopologicalSpace (cover Q A).space :=
  inferInstanceAs (TopologicalSpace (Q × A.space))

theorem insert_continuous : Continuous (insert Q A).map :=
  continuous_const.prodMk continuous_id

variable [DiscreteTopology Q]

instance copiesContinuous [ContinuousConstSMul A.group A.space] :
    ContinuousConstSMul (cover Q A).group (cover Q A).space where
  continuous_const_smul u :=
    ((continuous_of_discreteTopology (f:=fun b : Q => u.1 * b)).comp continuous_fst).prodMk
      ((continuous_const_smul u.2).comp continuous_snd)

theorem collapse_presentation : Presentation (collapse Q A) where
  cont := continuous_snd
  onto := fun x => ⟨(1,x),rfl⟩
  openMap := isOpenMap_snd
  localInj := by
    change IsLocallyInjective (Prod.snd : Q × A.space → A.space)
    rintro ⟨u,x⟩
    refine ⟨_,(isOpen_discrete {u}).prod isOpen_univ,⟨rfl,trivial⟩,?_⟩
    rintro ⟨a,y⟩ ⟨rfl,_⟩ ⟨b,z⟩ ⟨rfl,_⟩ e
    exact Prod.ext rfl e
  hom := by
    rintro ⟨a,x⟩ ⟨b,y⟩ g e
    refine ⟨(a*b⁻¹,g),⟨rfl,Prod.ext (inv_mul_cancel_right _ _) e⟩,?_⟩
    rintro ⟨u,v⟩ ⟨h,d⟩
    have w : u * b = a := congrArg Prod.fst d
    exact Prod.ext (by rw [← w,mul_inv_cancel_right]) h

end Copies

end LeanK6.Divisibility.Moduli
end
