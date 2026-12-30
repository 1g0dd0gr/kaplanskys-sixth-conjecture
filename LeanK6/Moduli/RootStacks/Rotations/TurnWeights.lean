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

public import LeanK6.Moduli.RootStacks.Rotations.TurnGauge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement

variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [CommGroup M] [CommGroup N]

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open RootForms.Refinement

variable {C D : Tree 3} [NeZero r] {x y : Stable 3 r} {p q : ArrayAt 3 ℂˣ}
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

abbrev Total (x : Stable 3 r) (p : ArrayAt 3 ℂˣ) := Adapted (reconstruct x) x p

theorem Total.restricts (u : Total x p) (h : x ∈ C.vicinity) : Adapted C x p :=
  fun {_ _} e => u (same_everywhere e (mem_locus.mpr h))

theorem Total.flips (u : Total x p) :
    Total (mirror x) (rotateArray (orientation r) p) := by
  intro A B e
  apply flipped (RootCurve.around x) u
  rw [flip_class]
  change A.Same B (base (forget x))
  rw [← mirror_base]
  exact e

def values (g : Gauge 3 r) : ArrayAt 3 ℂˣ := fun i j => (g.val i j).val

theorem values_rotate (g : Gauge 3 r) :
    values (turnGauge r g) = motion (values g) := by
  funext i j
  rw [values,turn_motion]
  exact motion_map _ (rootsOfUnity r ℂ).subtype _ _

theorem Total.moves (u : Total y q) {g : Gauge 3 r} (e : rotate g y = x) :
    Total x (values g * q) := by
  intro A B w
  have d : A.Same B (forget y) := (RootCurve.project_eq e).symm ▸
    (show A.Same B (forget x) from w)
  change (↑((atDist (values g) A * atDist q A) / (atDist (values g) B * atDist q B)) : ℂ) = _
  rw [mul_div_mul_comm,Units.val_mul,u d,← e,d.le.rotate_root]
  rfl

omit [NeZero r] in
theorem signal_values (g : Gauge 3 r) (k : Index 3) :
    signal D (values g) k = (weightAt h₃ D g k).val := by
  refine (signal_map D g.val (rootsOfUnity r ℂ).subtype k).symm.trans ?_
  apply congrArg Subtype.val
  rcases k with (_|i)|P
  · rfl
  · rfl
  rw [signal,weightAt,Sum.elim_inr,Cut.factor]
  split <;> rfl

theorem Total.overlap (u : Total x p) (a : x ∈ C.vicinity) (b : x ∈ D.vicinity)
    {k : Index 3} (l : Live C k) (d : Live D k) :
    (↑(signal C p k / signal D p k) : ℂ) = rescale h₃ D C x k := by
  have m := mem_locus.mpr a
  have n := mem_locus.mpr b
  rcases k with (_|i)|P
  · exact u ((Distance.marking_at h₃ m none).same (Distance.marking_at h₃ n none))
  · rw [signal,signal,inv_div_inv,mul_div_mul_left_eq_div]
    exact u ((Distance.marking_at h₃ n (some i)).same (Distance.marking_at h₃ m (some i)))
  let V := P.strand (C:=C) l
  let W := P.strand (C:=D) d
  have v := (axis V).low_agree (axis W) rfl m n
  have w := (axis V).high_agree (axis W) rfl m n
  rw [signal_node p (V:=V) rfl,signal_node p (V:=W) rfl,nodeValue,nodeValue,
    div_div_div_comm,div_eq_mul_inv,inv_div,Units.val_mul,u v,u w.symm]
  simp only [rescale,Sum.elim_inr,Cut.transitionRoot,
    dite_eq_left (show P.val ∈ C.vertices from l),dite_eq_left (show P.val ∈ D.vertices from d)]
  rfl

theorem Total.comparison (u : Total x p) (a : x ∈ C.vicinity) (b : x ∈ D.vicinity)
    {g : Gauge 3 r} (e : p / q = values g)
    {k : Index 3} (l : Live C k) (d : Live D k) :
    (↑(signal C p k / signal D q k) : ℂ) = Sew.scale h₃ C D x g k := by
  rw [← div_mul_div_cancel (signal C p k) (signal D p k),← signal_div,e,signal_values,
    Units.val_mul,u.overlap a b l d]
  rfl

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
