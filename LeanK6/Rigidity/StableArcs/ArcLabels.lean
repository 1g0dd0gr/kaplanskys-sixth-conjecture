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

public import LeanK6.Rigidity.StableArcs.ArcOpen

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open Geo Geo.SphericalChart ColoredDisk ColoredDisk.FramedLifts LocalSystems.Arithmetic.Curve
open Geo.PointCollisions Geo.Rotate.Node Geo.Latitude Geo.Latitude.Ramification
open Polynomial
open NodeFamily
variable {α : Type*} (p : List α) (x : LocalSystems.Tests p)


structure Labels (m : ℕ) where
  e : Option (Fin m) ≃ Fin p.length
  outer : ¬ moving p x (e none)
  P : Pattern m
  moves : ∀ i : Fin m, P.near i ↔ moving p x (e (some i))

variable {p x}

theorem labels (F : Smoothing p x) : Nonempty (Labels p x (p.length - 1)) := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp F.stable.1
  obtain ⟨o,ho,b,hb,ob⟩ := one_lt_card.mp F.stable.2
  have l : 2 ≤ p.length := le_trans F.stable.1 (by simpa using card_le_univ (child p x))
  have a : moving p x u := (mem_filter.mp hu).2
  have c : moving p x v := (mem_filter.mp hv).2
  have d : ¬moving p x o := fun g => mem_compl.mp ho (mem_filter.mpr ⟨mem_univ _,g⟩)
  let r : Option (Fin (p.length - 1)) ≃ Fin p.length :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]; omega)
  let e := r.trans (Equiv.swap (r none) o)
  have he : e none = o := Equiv.swap_apply_left _ _
  have remap (z : Fin p.length) (hz : o ≠ z) : ∃ i, e (some i) = z := by
    obtain ⟨_|i,h⟩ := e.surjective z
    · exact absurd (he.symm.trans h) hz
    · exact ⟨i,h⟩
  obtain ⟨u',eu⟩ := remap u (fun h => d (h.symm ▸ a))
  obtain ⟨v',ev⟩ := remap v (fun h => d (h.symm ▸ c))
  obtain ⟨b',eb⟩ := remap b ob
  have s : ¬moving p x b := fun g => mem_compl.mp hb (mem_filter.mpr ⟨mem_univ _,g⟩)
  let P : Pattern (p.length - 1) :=
    ⟨fun i => moving p x (e (some i)),u',v',b',eu.symm ▸ a,ev.symm ▸ c,eb.symm ▸ s,
     fun h => uv (eu.symm.trans ((congrArg (fun i => e (some i)) h).trans ev))⟩
  exact ⟨e,he.symm ▸ d,P,fun _ => Iff.rfl⟩

namespace Labels
variable (L : Labels p x m)

def family : Family L.P (BaseRing p x) where
  δ := regular p x delta
  pole := regular p x (position p x (L.e none))
  pos i := regular p x (position p x (L.e (some i)))
  inner i := regular p x (C (label p x (L.e (some i))))
  relation i h := by rw [position,ite_eq_left ((L.moves i).mp h),map_mul]
  finite i := invertible p x (L.e.injective.ne (by simp)) (fun h => L.outer h.1)
  split h g := invertible p x (L.e.injective.ne (fun t => h (Option.some.inj t)))
    (fun t => g ⟨(L.moves _).mpr t.1,(L.moves _).mpr t.2⟩)
  separate h _ _ := by
    rw [← map_sub,← map_sub]
    exact constant_unit p x (distinct p x (L.e.injective.ne (fun t => h (Option.some.inj t))))

def vectors (F : Smoothing p x) (z : Option (Fin m)) : (BaseRing p x)ˣ :=
  (constant_unit p x (F.nonvanishing (L.e z))).unit

def realized (F : Smoothing p x) : L.family.Model (L.vectors F) :=
  L.family.present (L.vectors F)

end Labels

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
