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

public import LeanK6.ColoredSpheres.RibbonOperators.Chords
public import LeanK6.Rigidity.Cohomology.Geometry.Torus

@[expose] public section

/-! Ordered motions represented by a pure disk braid and the windings
of its frames. Chord generation passes to every spherical root quotient. -/
noncomputable section
namespace LeanK6.PeriodMaps.Detection

open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

structure Motions (n : ℕ) (G : Type) [Group G] where
  disk : ordered n →* G
  wind : Torus.Wind (Fin n) →* G
  factor : ∀ g, ∃ a b, g = disk a * wind b

namespace Motions
variable {n : ℕ} {G : Type} [Group G] (d : Motions n G)

/-- The diagonal marks the individual frame rotations. Use one of the
two orderings of every pair for the chord on the chosen side. -/
def chord (a b : Fin n) : G :=
  if a = b then d.wind (Torus.axis a)
  else if a < b then
    d.disk ⟨Chords.chord n a.val (b.val-a.val-1), Chords.chord_mem _ _ _⟩
  else 1

theorem generated : Subgroup.closure (Set.range (Function.uncurry d.chord)) = ⊤ := by
  let M := Subgroup.closure (Set.range (Function.uncurry d.chord))
  have here (i j : Fin n) : d.chord i j ∈ M :=
    Subgroup.subset_closure (show d.chord i j ∈ Set.range (Function.uncurry d.chord) from
      ⟨(i,j),rfl⟩)
  have hw : ⊤ ≤ M.comap d.wind := by
    rw [← Torus.generated (J:=Fin n), Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    change d.wind (Torus.axis i) ∈ M
    simpa only [chord, if_true] using here i i
  have hd : ordered n ≤ (M.comap d.disk).map (ordered n).subtype := by
    refine (Chords.ordinary_generation (m := n)).ge.trans ((Subgroup.closure_le _).mpr ?_)
    rintro _ ⟨i,t,h,rfl⟩
    let a : Fin n := ⟨i,by omega⟩
    let b : Fin n := ⟨i+t+1,h⟩
    have ab : a < b := by change i < i+t+1; omega
    have e : b.val-a.val-1 = t := by change i+t+1-i-1 = t; omega
    let u : ordered n := ⟨Chords.chord n i t,Chords.chord_mem _ _ _⟩
    refine ⟨u,?_,rfl⟩
    change d.disk u ∈ M
    have hin := here a b
    rw [chord, if_neg (ne_of_lt ab), if_pos ab] at hin
    simp only [e] at hin
    exact hin
  rw [eq_top_iff]
  intro g _
  obtain ⟨a,b,rfl⟩ := d.factor g
  obtain ⟨t,ht,e⟩ := hd a.property
  have eq : t = a := Subtype.ext e
  subst t
  exact M.mul_mem ht (hw (Subgroup.mem_top b))

end Motions
end LeanK6.PeriodMaps.Detection
