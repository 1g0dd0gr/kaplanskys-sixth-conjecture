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

public import LeanK6.Moduli.Stacks.LocalCharts.Charted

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

structure Based (o : A.Orb) where
  target : A.Orb
  path : o ⟶ target

def endpoint (o : A.Orb) : Setoid (Based o) where
  r p q := Vertical (inv p.path ≫ q.path)
  iseqv := {
    refl p := by rw [IsIso.inv_hom_id]; exact vertical_id _
    symm := by
      intro p q h
      simpa only [Groupoid.inv_eq_inv,IsIso.inv_comp,IsIso.inv_inv] using vertical_inv h
    trans := by
      intro p q r h k
      simpa only [Category.assoc,IsIso.hom_inv_id_assoc] using vertical_comp h k
  }

def Sheet (o : A.Orb) := Quotient (endpoint o)

def arrive (p : o ⟶ x) : Sheet o := Quotient.mk (endpoint o) ⟨x,p⟩

theorem same (p : o ⟶ x) (q : o ⟶ y) :
    arrive p = arrive q ↔ Vertical (inv p ≫ q) :=
  Quotient.eq

theorem add_jump (p : o ⟶ x) (f : x ⟶ y) (h : Vertical f) :
    arrive (p ≫ f) = arrive p := by
  apply Eq.symm
  rw [same, IsIso.inv_hom_id_assoc]
  exact h

theorem arrive_surjective (u : Sheet o) : ∃ r : Based o, arrive r.path = u :=
  Quotient.exists_rep u

noncomputable def pick (u : Sheet o) := (arrive_surjective u).choose

theorem picked (u : Sheet o) : arrive (pick u).path = u := (arrive_surjective u).choose_spec

theorem induction {motive : Sheet o → Prop} (u : Sheet o)
    (h : ∀ {x : A.Orb} (p : o ⟶ x), motive (arrive p)) : motive u := by
  rw [← picked u]
  exact h _

instance : Nonempty (Sheet o) := ⟨arrive (𝟙 o)⟩

def translate (g : o ⟶ o) : Sheet o → Sheet o :=
  Quotient.lift (s := endpoint o) (fun p => arrive (g ≫ p.path)) (by
    intro p q h
    rw [same]
    simpa only [IsIso.inv_comp,Category.assoc,IsIso.inv_hom_id_assoc] using
      (show Vertical (inv p.path ≫ q.path) from h))

instance : MulAction (o ⟶ o) (Sheet o) where
  smul := translate
  one_smul u := by
    obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective u
    change arrive (𝟙 o ≫ p) = arrive p
    rw [Category.id_comp]
  mul_smul g h u := by
    obtain ⟨⟨x,p⟩,rfl⟩ := arrive_surjective u
    change arrive ((g ≫ h) ≫ p) = arrive (g ≫ h ≫ p)
    rw [Category.assoc]

theorem translate_arrive (g : o ⟶ o) (p : o ⟶ x) :
    g • arrive p = arrive (g ≫ p) := rfl

abbrev universal (o : A.Orb) : Cover where
  group := o ⟶ o
  space := Sheet o

end LeanK6.Divisibility.Uniformization
end

