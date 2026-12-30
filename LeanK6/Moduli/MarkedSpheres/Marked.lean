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

public import LeanK6.Moduli.MarkedSpheres.PresentationCover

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

namespace Grafted
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

abbrev Marked (J : Join t s n a) (r : ℕ) [NeZero r] :=
  {x : Stable n r // forget x ∈ boundary J}

theorem graft_forget (x : Stable t r) (y : Stable s r) :
    forget (J.graft x y) = clutch J (forget x) (forget y) := by
  apply Curves.injective
  rw [coords_forget,clutch_coords,coords_forget,coords_forget,project_graft]

def attach (p : Stable t r × Stable s r) : Marked J r :=
  ⟨J.graft p.1 p.2, by rw [graft_forget]; exact has_seam J hs _ _⟩

theorem attach_continuous : Continuous (attach J hs (r:=r)) :=
  J.graft_continuous.subtype_mk _

theorem out_stable (x : Stable t r) (y : Stable s r) (i k j : Fin t) :
    (J.graft x y).val (outMap J i) (outMap J k) (outMap J j) = x.val i k j := by
  rw [J.graft_val,Join.ratio]
  by_cases h : outMap J i ∈ run n a s ∧ outMap J j ∈ run n a s
  · have e : i = j := by simpa using J.out_same h.1 h.2
    rw [ite_eq_left h,e,stable_self x]
    by_cases hk : outMap J k ∈ run n a s
    · rw [ite_eq_left hk,stable_self]
    rw [ite_eq_right hk,ite_eq_left rfl]
  rw [ite_eq_right h,out_choice,out_choice,out_choice]

theorem in_stable (x : Stable t r) (y : Stable s r) (i k j : Fin s) :
    (J.graft x y).val (inMap J i) (inMap J k) (inMap J j) = y.val i k j := by
  rw [J.graft_val,Join.ratio]
  simp [inMap_mem]

theorem graft_injective : Function.Injective (fun p : Stable t r × Stable s r => J.graft p.1 p.2) := by
  intro x y e
  dsimp only at e
  refine Prod.ext (Subtype.ext (funext fun i => funext fun k => funext fun j => ?_))
    (Subtype.ext (funext fun i => funext fun k => funext fun j => ?_))
  · rw [← out_stable J x.1 x.2,← out_stable J y.1 y.2,e]
  rw [← in_stable J x.1 x.2,← in_stable J y.1 y.2,e]

theorem attach_injective : Function.Injective (attach J hs (r:=r)) :=
  fun _ _ h => graft_injective J (congrArg Subtype.val h)

def spin (g : Gauge n r) (x : Marked J r) : Marked J r :=
  ⟨rotate g x.val,by rw [← (orbit_iff (x:=x.val) (y:=rotate g x.val)).mp ⟨g,rfl⟩]; exact x.property⟩

theorem spin_continuous (g : Gauge n r) : Continuous (spin J g) :=
  ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _

instance spinAction : MulAction (Gauge n r) (Marked J r) where
  smul := spin J
  one_smul _ := Subtype.ext (rotate_one _)
  mul_smul _ _ _ := Subtype.ext (rotate_mul _ _ _)

instance spinConst : ContinuousConstSMul (Gauge n r) (Marked J r) :=
  ⟨spin_continuous J⟩

theorem spin_val (g : Gauge n r) (x : Marked J r) : (g • x).val = rotate g x.val := rfl

def component (r : ℕ) [NeZero r] : Cover := ⟨Gauge n r,Marked J r⟩

instance componentTop : TopologicalSpace (component J r).space :=
  inferInstanceAs (TopologicalSpace (Marked J r))

instance componentCont : ContinuousConstSMul (component J r).group (component J r).space :=
  spinConst J

def toStable (r : ℕ) [NeZero r] : Cover.Map (component J r) (rooted n r) where
  hom := MonoidHom.id _
  map x := x.val
  equiv _ _ := rfl

end Grafted

end LeanK6.Divisibility.Moduli
end
