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

public import LeanK6.Moduli.RootStacks.Ratios.Underlying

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
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Ordinary

variable {C D : Tree m} {R : Type} [CommRing R]

def slice (q : Coarse C R) : Slice C 1 R where
  shape := q.shape
  root := q.normal
  admissible := by simpa only [pow_one] using q.admissible

theorem base (q : Coarse C R) : (slice q).base = q :=
  Coarse.ext rfl (funext fun _ => pow_one _)

theorem sectionVal (x : Slice C 1 R) (k : Index m) : x.base.sectionAt k = x.sectionVal k := by
  rcases k with a|a
  · rfl
  simp only [Coarse.sectionAt,Slice.base,Slice.sectionVal,pow_one]

variable [Fact (2 ≤ m)]

def lift [Algebra ℂ R] {x : Slice C 1 R} {y : Slice D 1 R} (h : x.base.Common y.base) :
    Slice.Arrow x y where
  base := h
  scale := h.weight Fact.out
  linear k := pow_one _
  sections k := by rw [← sectionVal,← sectionVal,h.weight_section]

theorem unique [Algebra ℂ R] {x : Slice C 1 R} {y : Slice D 1 R}
    (p q : Slice.Arrow x y) : p = q := by
  apply Slice.Arrow.ext
  intro k
  exact (pow_one _).symm.trans ((p.linear k).trans ((q.linear k).symm.trans (pow_one _)))

def arrow {x y : Local m 1 S} (h : (entries x).Rel (entries y)) : x ⟶ y :=
  lift (x:=read x) (y:=read y) (Data.common_iff.mpr h)

theorem local_unique {x y : Local m 1 S} (p q : x ⟶ y) : p = q :=
  unique (x:=read x) (y:=read y) p q

variable {X Y : Section (roots m 1) S}

def descend (h : (underlying X).Rel (underlying Y)) : X ⟶ Y where
  app f hx hy := arrow (h f hx hy)
  natural _ _ _ _ := local_unique _ _

theorem thin (p q : X ⟶ Y) : p = q :=
  Section.Hom.ext fun _ _ _ => local_unique _ _

theorem iso_iff (X Y : Section (roots m 1) S) :
    Nonempty (X ≅ Y) ↔ (underlying X).value = (underlying Y).value :=
  ⟨fun ⟨e⟩ => (Family.eq_iff _ _).mpr (underlying_change e.hom),
    fun h => ⟨asIso (descend ((Family.eq_iff _ _).mp h))⟩⟩

def full (m : ℕ) [Fact (2 ≤ m)] (S : Site) : (forget m 1 S).FullyFaithful where
  preimage p := descend ((Family.eq_iff _ _).mp (Discrete.eq_of_hom p))
  preimage_map _ := thin _ _
  map_preimage _ := Subsingleton.elim _ _

end Ordinary

end LeanK6.Divisibility.RootAlgebra.Ratios
end
