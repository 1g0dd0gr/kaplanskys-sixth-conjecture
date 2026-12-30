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

public import LeanK6.Moduli.RootStacks.Metrics.ClosedHermitianForm
public import LeanK6.Moduli.RootStacks.Atlases.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open RootMetric Orbifold.Coproduct

namespace One
variable (A : Orbifold.Atlas)

abbrev family := fun _ : Unit => A

abbrev arg := (Orbifold.Coproduct.atlas (family A)).Orb

abbrev into : A.Orb ⥤ arg A := embed (family A) ()

abbrev out : arg A ⥤ A.Orb := combine (family A) fun _ => 𝟭 A.Orb

theorem project {x y : A.Orb} (p : x ⟶ y) :
    (out A).map ((into A).map p) = p :=
  congrArg (CategoryTheory.Sigma.desc (fun _ : Unit => 𝟭 A.Orb)).map (split_embed (family A) p)

theorem include_project {x y : arg A} (p : x ⟶ y) :
    (into A).map ((out A).map p) = p := by
  obtain ⟨_,a,rfl⟩ := all_objects (family A) x
  obtain ⟨_,b,rfl⟩ := all_objects (family A) y
  obtain ⟨u,rfl⟩ := (into A).map_surjective p
  rw [project]

def single : arg A ≌ A.Orb where
  functor := out A
  inverse := into A
  unitIso := NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y p
    change p ≫ 𝟙 _ = 𝟙 _ ≫ (into A).map ((out A).map p)
    rw [include_project]
    exact (Category.comp_id p).trans (Category.id_comp p).symm)
  counitIso := NatIso.ofComponents (fun x => Iso.refl x) (by
    intro x y p
    change (out A).map ((into A).map p) ≫ 𝟙 _ = 𝟙 _ ≫ p
    rw [project]
    exact (Category.comp_id p).trans (Category.id_comp p).symm)
  functor_unitIso_comp x := by
    change (out A).map (𝟙 x) ≫ 𝟙 _ = _
    rw [(out A).map_id,Category.id_comp]

end One

abbrev curves (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] := (metricStack m r).stack

def toPart (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (curves m r).Orb ≌ (Bundled.presentation m r).atlas.Orb :=
  One.single (Bundled.presentation m r).atlas

def toCurveAtlas (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (curves m r).Orb ≌ (RootSpace.atlas m r).Orb :=
  (toPart m r).trans (RootSpace.algebraicComparison m r)

def toRoots (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (curves m r).Orb ≌ (Orbifold.rootAtlas m r).Orb :=
  (toCurveAtlas m r).trans RootSpace.result

theorem project_part {x y : (Bundled.presentation m r).atlas.Orb} (p : x ⟶ y) :
    (toPart m r).functor.map (((curves m r).dm.includePart ()).map p) = p :=
  One.project _ p

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
