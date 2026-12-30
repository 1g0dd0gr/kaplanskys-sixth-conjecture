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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationVanish
public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedQuotient
public import LeanK6.Moduli.UniversalCurve.Fibers.ReducedQuotientDetect

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

open FamilyOf
variable {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop} {D : Distance m}
variable {F G : curve (X:=X) hm d ⟶ line S}

namespace Test

variable [IsLocalRing X.unop] (k : Test hm d D F G)

include k

theorem zero_gap (q : Direction (π hm d) F G) (c : Cell F G) : c.gap = 0 := by
  let f := toBase (π hm d) c.u
  let I := IsLocalRing.maximalIdeal X.unop
  have sq : c.u ≫ π hm d = send f := (toBase_eq _ _).symm
  have : _root_.IsReduced (c.T.unop ⧸ I.map f.unop.hom.toRingHom) :=
    reduced_quotient hm d c.u f sq I
  have h : Flat (π (X:=X) hm d).left := FamilyOf.flat hm d
  have l : Flat (send f).left := by
    rw [← sq]
    exact inferInstanceAs (Flat (c.u.left ≫ (π hm d).left))
  rw [q.scale]
  apply (socle_flat q.r q.nz q.small f l _).mpr
  by_contra n
  obtain ⟨K,_,_,_,g,r,hg⟩ := closed_detect f _ n
  exact r (k.zero_coefficient q c g hg)

theorem eq_of_small (a : Small (π hm d) F G) : F = G := by
  by_contra n
  obtain ⟨q⟩ := exists_direction k.parallel n a
  apply n
  apply Congruent.bot (p:=π hm d)
  refine congruent_of_cells k.parallel Set.univ ?_ ?_
  · intro t
    obtain ⟨c,l⟩ := k.parallel.cover t
    exact ⟨c,trivial,l⟩
  intro c _
  rw [k.zero_gap q c]
  exact zero_mem _

theorem eq_local : F = G := by
  have : IsProper (π (X:=X) hm d).left := FamilyOf.proper hm d
  have : CompactSpace (space X).left := inferInstanceAs (CompactSpace (PrimeSpectrum X.unop))
  have : CompactSpace (curve (X:=X) hm d).left :=
    QuasiCompact.compactSpace_of_compactSpace (π hm d).left
  by_contra ne
  obtain ⟨I,hI⟩ := maximal_failure (π hm d) k.parallel ne
  have r : I ≠ ⊤ := by
    intro e
    exact hI.1 (e.symm ▸ congruent_top)
  have : IsLocalRing (X.unop ⧸ I) := quotient_local (X:=X) I r
  let v := closedMap (X:=X) I
  have w := baseChange_cartesian hm d v
  apply survives w hI.1
  exact (k.change v).eq_of_small (fun r hr => through_nonzero w hI r hr)

end Test

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
