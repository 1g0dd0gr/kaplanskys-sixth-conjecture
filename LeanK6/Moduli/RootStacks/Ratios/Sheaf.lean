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

public import LeanK6.Moduli.RootStacks.Ratios.Families

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


def global (d : Data m S.unop) : CrossRatios m S := (Family.single d).value

theorem pull_global (d : Data m S.unop) (f : T ⟶ S) :
    pull f (global d) = global (d.push f.unop.hom.toRingHom) := rfl

theorem global_iff {d e : Data m S.unop} : global (S:=S) d = global e ↔ d.Rel e := by
  refine ⟨fun h => (Family.eq_iff _ _).mp h (𝟙 S) trivial trivial,?_⟩
  exact fun h => (Family.eq_iff _ _).mpr fun f _ _ => h.push f.unop.hom.toRingHom

theorem Family.local_value (X : Family m S) (f : T ⟶ S) (h : X.domain f) :
    pull f X.value = global (X.data f h) :=
  (Family.eq_iff _ _).mpr fun g _ _ => (X.change f h g).symm

def presheaf (m : ℕ) : Siteᵒᵖ ⥤ Type 1 where
  obj S := CrossRatios m S.unop
  map f := ↾(pull f.unop)
  map_id _ := by ext x; exact pull_id x
  map_comp _ _ := by ext x; exact (pull_comp _ _ x).symm

namespace Matching

variable {P : Sieve S} {x : Presieve.FamilyOfElements (presheaf m) P.arrows}
variable (e : x.SieveCompatible)

def trivialized (e : x.SieveCompatible) : Sieve S where
  arrows := fun {T} f => ∃ h : P f, ∃ d : Data m T.unop, global d = x f h
  downward_closed := by
    rintro T U f ⟨hf,d,l⟩ g
    refine ⟨P.downward_closed hf g,d.push g.unop.hom.toRingHom,?_⟩
    exact (congrArg (pull g) l).trans (e f g hf).symm

theorem cover (h : P ∈ etaleTopology S) : trivialized e ∈ etaleTopology S := by
  apply etaleTopology.transitive h
  intro T f hf
  let X : Family m T := Quotient.out (x f hf : CrossRatios m T)
  have a : X.value = x f hf := Quotient.out_eq _
  refine etaleTopology.superset_covering ?_ X.cover
  intro U g hg
  refine ⟨P.downward_closed hf g,X.data g hg,?_⟩
  exact (X.local_value g hg).symm.trans ((congrArg (pull g) a).trans (e f g hf).symm)

def invariant (f : T ⟶ S) (h : trivialized e f) := h.choose_spec.choose

theorem invariant_eq (f : T ⟶ S) (h : trivialized e f) :
    global (invariant e f h) = x f h.choose := h.choose_spec.choose_spec

def join (h : P ∈ etaleTopology S) : Family m S where
  domain := trivialized e
  cover := cover e h
  data f hf := invariant e f hf
  change f hf g := by
    apply (global_iff (S:=_)).mp
    exact (congrArg (pull g) (invariant_eq e f hf)).trans
      ((e f g hf.choose).symm.trans (invariant_eq e (g ≫ f) _).symm)

theorem join_eq (h : P ∈ etaleTopology S) (f : T ⟶ S) (hf : P f) :
    pull f (join e h).value = x f hf := by
  apply separated (etaleTopology.pullback_stable f (cover e h))
  intro U g hg
  rw [pull_comp,(join e h).local_value _ hg]
  exact (invariant_eq e (g ≫ f) hg).trans (e f g hf)

end Matching

theorem sheaf (m : ℕ) : Presheaf.IsSheaf etaleTopology (presheaf m) := by
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro S P h x hx
  have e := hx.to_sieveCompatible
  refine ⟨(Matching.join e h).value,fun ⦃_⦄ f hf => Matching.join_eq e h f hf,?_⟩
  intro y hy
  exact separated h y _ fun f hf => (hy f hf).trans (Matching.join_eq e h f hf).symm

def moduli (m : ℕ) : Sheaf etaleTopology (Type 1) := ⟨presheaf m,sheaf m⟩

end LeanK6.Divisibility.RootAlgebra.Ratios
end
