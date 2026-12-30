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

public import LeanK6.Moduli.UniversalCurve.Clutching.Collapsed
public import LeanK6.Moduli.UniversalCurve.Clutching.CommonAxes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Data.Moving Components

variable {m r t s n a : ℕ} {R S K : Type} [CommRing R] [CommRing S] [Field K]
variable {C : Tree t} {D : Tree s} {G : Tree n} {J : Join t s n a}
variable {x : Data t R} {y : Data s R} {z : Data n R}
variable {i j k b : Fin n}

open Sew

theorem Select.push {φ : Fin m ↪ Fin n} {q : Data m R} (e : Select φ z q) (f : R →+* S) :
    Select φ (z.push f) (q.push f) := fun _ _ h _ => (e h _).push f

theorem Select.detection [Algebra ℂ R] {φ : Fin m ↪ Fin n} {q : Data m R}
    (d : Detected R) (e : ∀ f : R →+* ℂ, Select φ (z.push f) (q.push f)) : Select φ z q := by
  intro i j h k
  unfold Homogeneous.Agree
  apply d.equal
  intro f
  rw [map_mul,map_mul]
  exact e f h k

theorem Weld.unique {z' : Data n R} (h : Weld J x y z) (g : Weld J x y z') : z.Rel z' := by
  intro i k j
  by_cases e : i = j
  · subst j
    rw [z.diag,z'.diag,zero_mul,zero_mul]
  exact (h e k).trans (g e k).symm

variable [Algebra ℂ R]

theorem select_keep {T : Tree m} (φ : Fin m ↪ Fin n)
    (h : Curves.retain φ G.classOf = T.classOf) (u : Coarse G R) :
    Select φ (Data.coordinates u) (Data.coordinates (Retain.keep φ h u)) := by
  obtain ⟨A,_,_,d,b,f,rfl⟩ := u.generic
  rw [← Retain.keep_push,← Data.coordinates_push,← Data.coordinates_push]
  apply Select.push
  apply Select.detection d
  intro g
  rw [Data.coordinates_push,Data.coordinates_push,Retain.keep_push]
  intro i j _ k
  apply cross_eq
  change quot ((b.push g).fraction (φ i) (φ k) (φ j)).1
    ((b.push g).fraction (φ i) (φ k) (φ j)).2 =
    quot ((Retain.keep φ h (b.push g)).fraction i k j).1
      ((Retain.keep φ h (b.push g)).fraction i k j).2
  rw [← Coarse.fraction_complex,← Coarse.fraction_complex,Retain.keep_complex,Curves.retain_coords]

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)]

def branch (g : Grafted J C D G) (u : Coarse G R) : CutAxis J (Data.coordinates u) :=
  axisAt g (Data.fits u)

theorem branch_parameter (g : Grafted J C D G) (u : Coarse G R) :
    (branch g u).chart.t = u.sectionAt (Band.node J) := by
  rw [← Universal.smoothing_coordinate,← Data.coefficient_eq (Data.Rel.refl (Data.coordinates u))]
  rw [Band.node,Data.coefficient,Sum.elim_inr,dite_eq_left (Band.seam_vertices J g)]
  rfl

theorem cut_iff (g : Grafted J C D G) (u : Coarse G R) :
    u.sectionAt (Band.node J) = 0 ↔
      Weld J (Data.coordinates (getL g u)) (Data.coordinates (getR g u)) (Data.coordinates u) := by
  rw [← branch_parameter g]
  exact ⟨fun h => (branch g u).extract h (select_keep _ (out_class g) u)
    (select_keep _ (in_class g) u),fun w => (branch g u).vanish w⟩

theorem regraft (g : Grafted J C D G) (u : Coarse G R) (e : u.sectionAt (Band.node J) = 0) :
    weld g (getL g u) (getR g u) = u :=
  Data.eq_of_rel ((from_chart g _ _).unique ((cut_iff g u).mp e))

end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
