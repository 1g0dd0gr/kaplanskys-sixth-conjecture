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

public import LeanK6.Rigidity.DiskTransport.Collapse
public import Mathlib.Topology.Subpath
public import LeanK6.Rigidity.SphereActions.Loop

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Paths

variable {X : Type} [TopologicalSpace X] {x y z : X}

abbrev atPoint (x : X) := FundamentalGroupoid.mk x
abbrev Based (x : X) := (atPoint x ⟶ atPoint x)

def walk (p : Path x y) : atPoint x ⟶ atPoint y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)

theorem walk_trans (p : Path x y) (q : Path y z) : walk (p.trans q) = walk p ≫ walk q :=
  Path.Homotopic.Quotient.mk_trans p q

theorem walk_symm (p : Path x y) : walk p.symm = Groupoid.inv (walk p) :=
  Path.Homotopic.Quotient.mk_symm p

theorem walk_refl (x : X) : walk (Path.refl x) = 𝟙 (atPoint x) :=
  Path.Homotopic.Quotient.mk_refl x

theorem walk_homotopic {p q : Path x y} (h : p.Homotopic q) : walk p = walk q :=
  Path.Homotopic.Quotient.eq.mpr h

theorem walk_surjective (x y : X) :
    Function.Surjective (walk (x:=x) (y:=y)) := Path.Homotopic.Quotient.mk_surjective

theorem walk_cast (P : ∀ {x y : X}, (atPoint x ⟶ atPoint y) → Prop)
    {u v : X} (p : Path x y) (l : u = x) (r : v = y)
    (h : P (walk (p.cast l r))) : P (walk p) := by subst u v; exact h

theorem subdivide {ι : Type} (U : ι → Set X)
    (o : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {x y : X}, (atPoint x ⟶ atPoint y) → Prop)
    (id : ∀ x : X, P (𝟙 (atPoint x)))
    (mul : ∀ {x y z : X} (p : atPoint x ⟶ atPoint y) (q : atPoint y ⟶ atPoint z),
      P p → P q → P (p ≫ q))
    (loc : ∀ i {x y : X} (p : Path x y), (∀ s, p s ∈ U i) → P (walk p)) :
    ∀ {x y : X} (p : atPoint x ⟶ atPoint y), P p := by
  intro x y p
  obtain ⟨p,rfl⟩ := walk_surjective x y p
  obtain ⟨t,t₀,mono,⟨n,h⟩,mesh⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (o i).preimage p.continuous) (fun u _ => Set.mem_iUnion.mpr (cover (p u)))
  have prog (k : ℕ) : P (walk (p.subpath 0 (t k))) := by
    induction k with
    | zero =>
      rw [t₀,p.subpath_self,walk_refl]
      exact id _
    | succ k prev =>
      obtain ⟨i,hi⟩ := mesh k
      have a (s : I) : p.subpath (t k) (t (k+1)) s ∈ U i := by
        have e : p.subpath (t k) (t (k+1)) s ∈ Set.range (p.subpath (t k) (t (k+1))) := ⟨s,rfl⟩
        rw [Path.range_subpath_of_le _ _ _ (mono k.le_succ)] at e
        exact Set.image_subset_iff.mpr hi e
      have e : walk (p.subpath 0 (t k)) ≫ walk (p.subpath (t k) (t (k+1))) =
          walk (p.subpath 0 (t (k+1))) :=
        Path.Homotopic.mk_subpath_trans_mk_subpath p _ _ _
      exact e ▸ mul _ _ prev (loc _ _ a)
  have q := prog n
  rw [h n le_rfl,p.subpath_zero_one] at q
  exact walk_cast P p p.source p.target q

end Paths

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
