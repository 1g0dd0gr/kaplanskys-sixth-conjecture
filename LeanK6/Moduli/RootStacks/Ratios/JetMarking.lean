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

public import LeanK6.Moduli.RootStacks.Fibers.Tangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 55000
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
open TrivSqZeroExt

variable {d : Data m R} [Algebra ℂ R] {q : Coarse T R} {p : Coarse U R}

def Frames (d : Data m R) (hm : 2 ≤ m) (T : Tree m) : Prop :=
  ∀ i, Moving.At d i (T.marking hm i)

theorem frames (hm : 2 ≤ m) (g : (coordinates q).Rel d) : d.Frames hm T := by
  intro i
  cases i with
  | some k =>
    refine Moving.Input.mk ?_ ?_
    · exact reaches_of _ _ (fun x _ => (Distance.marking_at hm x.curve_mem (some k)).1)
        (Coarse.Common.refl q) g
    intro j h
    apply contains_of _ _ _ (Coarse.Common.refl q) g
    intro x _
    exact (Distance.marking_at hm x.curve_mem (some k)).2 ⟨k,j,h⟩
      (Formula.endpoints ⟨k,j,h⟩ _).1
  | none =>
    intro i
    apply reaches_of _ _ _ (Coarse.Common.refl q) g
    intro x _
    have e : (T.marking hm none).locus x.curve = univ :=
      Distance.marking_at hm x.curve_mem none
    rw [e]
    exact mem_univ i

def atMarking {hm : 2 ≤ m} (a : d.Frames hm U) (b : d.Frames hm T) (i : Option (Fin m)) :
    R ≃ R :=
  (a i).compare (b i)

omit [Algebra ℂ R] in
theorem input_jet {hm : 2 ≤ m} (a : d.Frames hm U) (b : d.Frames hm T) (i : Fin m) (u : R) :
    atMarking a b (some i) u =
      d.slope (U.marking hm (some i)) (T.marking hm (some i)) * u :=
  (a (some i)).compare_input (b (some i)) u

omit [Algebra ℂ R] in
theorem output_jet {hm : 2 ≤ m} (a : d.Frames hm U) (b : d.Frames hm T) (u : R) :
    atMarking a b none u = d.slope (T.marking hm none) (U.marking hm none) * u :=
  (a none).compare_output (b none) u

theorem branch_jet (D : Cut m) (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices)
    (h : q.Common p) (g : (coordinates q).Rel d) :
    d.infinityJet (axis (D.strand w)).low (axis (D.strand v)).low =
      inr (d.slope (axis (D.strand v)).low (axis (D.strand w)).low) :=
  infinity_eq (slope_inverse (branch_axis D v w h g)
    (branch_axis D w v h.symm ((common_iff.mp h.symm).trans g)))

theorem parent_jet (D : Cut m) (v : D.val ∈ T.vertices) (w : D.val ∈ U.vertices)
    (h : q.Common p) (g : (coordinates q).Rel d) :
    let A := axis (D.strand w)
    let B := axis (D.strand v)
    d.finiteJet A.high B.high 0 =
      inl (d.read B.i B.j B.k * d.read B.i A.i B.j) + inr (d.slope A.high B.high) := by
  intro A B
  have s := contains_of A.high B.high (fun x u => A.high_le B rfl
    (overlap_complex.mp u) x.curve_mem) h g
  have b := (fits q).transfer g
  have z := b.finite B.below (show A.i ∈ (D.strand v).val.val from A.below.left)
  have c := b.finite B.above ((T.parent_above (D.strand v)).1 B.below.right)
  have e := (Reads.compose B.above.ne B.below.ne (Reads.zero d _ _) c z).read_eq
  rw [sub_zero,zero_add] at e
  rw [← e]
  exact finite_at s.1 s.2 (Reads.zero d A.i A.k)

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
