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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocUniform

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree Moduli.Grafted
open LeanK6.PeriodMaps.Spheres
open Finset

namespace Refinement

variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G G' : Tree n} {J : Join t s n a}
variable {T T' : Tree m} {M : Type} [CommGroup M]

theorem live_iff (e : T.classOf = T'.classOf) (k : Index m) : Live T k ↔ Live T' k := by
  rcases k with i|P
  · exact Iff.rfl
  change P.val ∈ T.vertices ↔ P.val ∈ T'.vertices
  rw [same_vertices (congrArg Curves.coords e)]

theorem other_locus (e : T.classOf = T'.classOf) : T.classOf ∈ T'.locus := e.symm ▸ T'.locus_self

variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)

theorem marking_agree (e : T.classOf = T'.classOf) (i : Option (Fin m)) :
    (T.marking hm i).Same (T'.marking hm i) T.classOf :=
  (Distance.marking_at hm T.locus_self i).same (Distance.marking_at hm (other_locus e) i)

theorem Uniform.signal_eq {p : ArrayAt m M} (x : Uniform T p)
    (e : T.classOf = T'.classOf) (k : Index m) (a : Live T k) :
    signal T p k = signal T' p k := by
  rcases k with (_ | i) | P
  · exact x (marking_agree e none)
  · rw [signal,signal,x (marking_agree e (some i))]
  let V := P.strand (C:=T) a
  let W := P.strand (C:=T') ((live_iff e _).mp a)
  rw [signal_node p (V:=V) rfl,signal_node p (V:=W) rfl,nodeValue,nodeValue,
    x ((axis V).low_agree (axis W) rfl T.locus_self (other_locus e)),
    x ((axis V).high_agree (axis W) rfl T.locus_self (other_locus e))]

def Agree (T : Tree m) (f g : Index m → M) : Prop :=
  ∀ k, Live T k → f k = g k

theorem compare_weights {p p' : ArrayAt m M} {f g : Index m → M}
    (e : T.classOf = T'.classOf) (u : Uniform T p) (v : p = p')
    (x : Records T p f) (y : Records T' p' g) : Agree T f g := by
  intro k b
  rw [x k b,y k ((live_iff e k).mp b),u.signal_eq e k b,v]

theorem whole_class (J : Join t s n a) (C : Tree t) (D : Tree s) :
    (whole J C D).classOf = clutch J C.classOf D.classOf :=
  Curves.injective ((grafted J C D).trans (clutch_coords J C.classOf D.classOf).symm)

end Refinement

end LeanK6.Divisibility.RootAlgebra.Sew
end
