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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowRegular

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

def opening (hm : 2 ≤ m) (p : Data.Moving d) (q : Slot T) : R :=
  d.minor T * test hm p q

theorem opening_push (hm : 2 ≤ m) (p : Data.Moving d) (f : R →+* B) (q : Slot T) :
    opening hm (p.push f) q = f (opening hm p q) := by
  rw [opening,opening,test_push,Data.minor_push,map_mul]

theorem opening_iff (hm : 2 ≤ m) (p : Data.Moving d) (q : Slot T) :
    IsUnit (opening hm p q) ↔ d.Fits T ∧ IsUnit (test hm p q) := by
  rw [opening,IsUnit.mul_iff,Data.minor_unit]

theorem prime_slot (hm : 2 ≤ m) (p : Data.Moving d) (I : Ideal R) [I.IsPrime] :
    ∃ (C : Tree m) (q : Slot C), opening hm p q ∉ I := by
  let K := FractionRing (R ⧸ I)
  let f := (algebraMap (R ⧸ I) K).comp (Ideal.Quotient.mk I)
  obtain ⟨q,h⟩ := field_slot (d.push f) hm (p.push f)
  have l := (opening_iff hm (p.push f) q).mpr ⟨Components.adapted _,h⟩
  rw [opening_push] at l
  refine ⟨_,q,fun x => l.ne_zero ?_⟩
  exact (congrArg (algebraMap (R ⧸ I) K) (Ideal.Quotient.eq_zero_iff_mem.mpr x)).trans
    (map_zero _)

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {X Y : Site} {a : Data m X.unop}

def sieve (hm : 2 ≤ m) (p : Data.Moving a) : Sieve X where
  arrows := fun {_} f => ∃ (C : Tree m) (q : Slot C),
    IsUnit (opening hm (p.push f.unop.hom.toRingHom) q)
  downward_closed := by
    rintro Y Z f ⟨C,q,h⟩ g
    exact ⟨C,q,(opening_push hm (p.push f.unop.hom.toRingHom) g.unop.hom.toRingHom q).symm ▸
      (h.map g.unop.hom.toRingHom)⟩

theorem jointly (hm : 2 ≤ m) (p : Data.Moving a) : JointlyEtale (sieve (X:=X) hm p) := by
  intro I hi
  obtain ⟨C,q,hq⟩ := prime_slot hm p I
  obtain ⟨B,_,_,f,hf,he,P,hP,k⟩ := Gather.basic_open _ I hi hq
  exact ⟨op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom f).op,⟨C,q,by
    rw [opening_push]; exact hf⟩,he,P,hP,k⟩

theorem cover (hm : 2 ≤ m) (p : Data.Moving a) : sieve (X:=X) hm p ∈ etaleTopology X :=
  covers_etale _ _ (jointly hm p)

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
