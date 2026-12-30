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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.FiberCharts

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


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {X Y Z : Site} {a : Data m X.unop}
variable (hm : 2 ≤ m) (h : a.Fits T) (q : Slot T)

def charts (u : Sections m X) : Sieve X where
  arrows := fun {Y} f => ∃ (b : Data m Y.unop) (U : Tree m) (k : b.Fits U)
    (r : Slot U) (z : Plane hm k r), restrict f u = (chart (X:=Y) hm k r z).val
  downward_closed := by
    rintro Y Z f ⟨b,U,k,r,z,e⟩ g
    exact ⟨imageOf b g,U,k.push g.unop.hom.toRingHom,r,push hm k g.unop.hom.toRingHom r z,
      (restrict_comp f g u).symm.trans ((congrArg (restrict g) e).trans
        (congrArg Subtype.val (chart_restrict hm k r z g)))⟩

theorem atlas (u : Sections m X) : charts hm u ∈ etaleTopology X := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep u
  apply etaleTopology.transitive p.base.cover
  intro Y f hf
  let v := p.moving f hf
  refine etaleTopology.superset_covering ?_ (cover (X:=Y) hm v)
  rintro Z g ⟨C,r,k⟩
  let w := v.push g.unop.hom.toRingHom
  have a := (opening_iff hm w r).mp k
  obtain ⟨z,l⟩ := (test_iff hm a.1 r w).mp a.2
  refine ⟨_,C,a.1,r,z,?_⟩
  change restrict (g ≫ f) p.value = _
  rw [← restrict_comp,local_value p f hf,represent_pull]
  exact congrArg (fun y => (embed (S:=Z) _ y).val) (point_eq.mpr (determines hm a.1 r w z l))

theorem over_base (u : CrossRatios m X) (v : Fiber u) (f : Y ⟶ X)
    (hf : charts hm v.val f) :
    ∃ (b : Data m Y.unop) (U : Tree m) (k : b.Fits U) (r : Slot U) (z : Plane hm k r),
      pull f u = global b ∧ restrict f v.val = (chart (X:=Y) hm k r z).val := by
  obtain ⟨b,U,k,r,z,e⟩ := hf
  refine ⟨b,U,k,r,z,?_,e⟩
  exact (congrArg (pull f) v.property.symm).trans ((projection_restrict f _).symm.trans
    ((congrArg projection e).trans (chart (X:=Y) hm k r z).property))

theorem forgetting_chart (u : CrossRatios (m+1) X) :
    ∃ P : Sieve X, P ∈ etaleTopology X ∧ ∀ {Y : Site} (f : Y ⟶ X), P f →
      ∃ (b : Data m Y.unop) (U : Tree m) (k : b.Fits U) (r : Slot U) (z : Plane hm k r),
        pull f (forget u) = global b ∧ pull f u = global (ofPlane hm k r z).augment := by
  let v : Fiber (forget u) := ⟨(oneMore m X).symm u,by
    rw [← projection_eq,Equiv.apply_symm_apply]⟩
  refine ⟨charts hm v.val,atlas hm v.val,?_⟩
  intro Y f hf
  obtain ⟨b,U,k,r,z,e,g⟩ := over_base hm _ v f hf
  refine ⟨b,U,k,r,z,e,?_⟩
  have h : oneMore m X v.val = u := (oneMore m X).apply_symm_apply u
  rw [← h,← oneMore_restrict,g]
  exact represent_augment (S:=Y) (ofPlane hm k r z)

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
