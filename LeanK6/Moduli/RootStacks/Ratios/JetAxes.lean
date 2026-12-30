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

public import LeanK6.Moduli.RootStacks.Ratios.Jets

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 29000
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


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d : Data m R} {A B : Distance m}

def reaches (d : Data m R) (A : Distance m) (i : Fin m) :=
  d.Reads A.a i A.b (d.read A.a i A.b)

def contains (d : Data m R) (A B : Distance m) :=
  d.reaches B A.a ∧ d.reaches B A.b

theorem slope_inverse (h : d.contains A B) (g : d.contains B A) :
    d.slope A B * d.slope B A = 1 := by
  have p := (Reads.compose B.ne A.ne h.1 h.2 g.1).unique (Reads.zero d B.a B.b)
  have q := (Reads.compose B.ne A.ne h.1 h.2 g.2).unique (Reads.one d B.ne)
  unfold slope
  linear_combination q - p

theorem infinity_change (h : d.contains A B) (g : d.contains B A) :
    (d.infinityJet A B).snd = d.slope B A := infinity_snd (slope_inverse h g)

variable [Algebra ℂ R] {q : Coarse T R} {p : Coarse U R}

theorem reaches_of (A : Distance m) (i : Fin m)
    (e : ∀ x : Coarse T ℂ, x.Meets U → i ∈ A.locus x.curve) (h : q.Common p)
    (g : (coordinates q).Rel d) : d.reaches A i := by
  have a : IsUnit ((coordinates q).den A.a i A.b) :=
    (Formula.second A.a i A.b : Formula (overlap T U)).unit
      (fun x u => (x.fraction_finite A.a i A.b).mpr (e x u)) q h.meets
  exact reads ((reads a).transfer g).unit

theorem contains_of (A B : Distance m)
    (e : ∀ x : Coarse T ℂ, x.Meets U → A.Inside B x.curve) (h : q.Common p)
    (g : (coordinates q).Rel d) : d.contains A B :=
  ⟨reaches_of B A.a (fun x u => e x u (Formula.endpoints A _).1) h g,
    reaches_of B A.b (fun x u => e x u (Formula.endpoints A _).2) h g⟩

theorem branch_axis (D : Cut m) (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices)
    (h : q.Common p) (g : (coordinates q).Rel d) :
    d.contains (axis (D.strand w)).low (axis (D.strand v)).low :=
  contains_of _ _ (fun x u => ((axis (D.strand w)).low_agree (axis (D.strand v)) rfl
    (overlap_complex.mp u) x.curve_mem).le) h g

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
