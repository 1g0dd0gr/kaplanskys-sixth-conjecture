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

public import LeanK6.Rigidity.Cohomology.Atlas.Match

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-!
Periods of locally exact forms are determined by the increments of compatible germs of
primitives. This definition applies to continuous paths in root coordinates.
-/
noncomputable section
open Set Filter Topology
open scoped unitInterval
namespace LeanK6.PeriodMaps.Atlas

variable {X Y V W J K : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [AddCommGroup W] {x y z : X} {u v : Y}

abbrev Form (X V J : Type*) [TopologicalSpace X] [AddCommGroup V] :=
  Charts X (Multiplicative V) J

namespace Form
variable (D : Form X V J) (E : Form Y W K)
  (φ : V →+ W) (p : Path x y) (q : Path u v)

def upgrade : Multiplicative V →* Multiplicative W where
  toFun a := Multiplicative.ofAdd (φ a.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (map_zero φ)
  map_mul' a b := congrArg Multiplicative.ofAdd (map_add φ a.toAdd b.toAdd)

def read : V := (D.T p).toAdd

theorem read_hom {a b : Path x y} (h : Path.Homotopic a b) : read D a = read D b := by
  obtain ⟨h⟩ := h
  exact congrArg Multiplicative.toAdd (D.hom h)

theorem read_cat (r : Path y z) : read D (p.trans r) = read D p + read D r :=
  congrArg Multiplicative.toAdd (D.read_trans p r)

theorem read_reverse : read D p.symm = -read D p :=
  congrArg Multiplicative.toAdd (D.read_symm p)

def Agree : Prop :=
  ∀ t i j, p t ∈ D.U i → q t ∈ E.U j →
    ∀ᶠ s in 𝓝 t, φ ((D.g i (p s)).toAdd - (D.g i (p t)).toAdd) =
      (E.g j (q s)).toAdd - (E.g j (q t)).toAdd

theorem Agree.readings (h : Agree D E φ p q) : φ (read D p) = read E q := by
  have h₀ : D.Matches E (upgrade φ) p q := by
    intro t i j hi hj
    filter_upwards [h t i j hi hj] with s hs
    change Multiplicative.ofAdd
      (φ (-(D.g i (p t)).toAdd + (D.g i (p s)).toAdd)) =
        Multiplicative.ofAdd (-(E.g j (q t)).toAdd + (E.g j (q s)).toAdd)
    rw [← sub_eq_neg_add,← sub_eq_neg_add,hs]
  exact congrArg Multiplicative.toAdd (h₀.transport D E (upgrade φ) p q)

def ZeroAlong : Prop :=
  ∀ t i, p t ∈ D.U i → ∀ᶠ s in 𝓝 t, φ ((D.g i (p s)).toAdd - (D.g i (p t)).toAdd) = 0

theorem ZeroAlong.zero (h : ZeroAlong D φ p) : φ (read D p) = 0 := by
  let E : Form X W Unit := {
    U := fun _ => univ
    op := fun _ => isOpen_univ
    cov := fun _ => ⟨(),mem_univ _⟩
    g := fun _ _ => 1
    trans := fun _ _ _ _ _ => Filter.Eventually.of_forall fun _ => rfl }
  have h₀ : Agree D E φ p p := by
    intro t i j hi _
    filter_upwards [h t i hi] with s hs
    rw [hs]
    exact (sub_self _).symm
  rw [h₀.readings D E φ p p,read,E.in_chart p () (fun _ => mem_univ _)]
  change ( (1 : Multiplicative W)⁻¹ * 1 ).toAdd = 0
  rw [inv_one,one_mul]
  rfl

end Form
end LeanK6.PeriodMaps.Atlas

