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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.Parameters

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

def Matches (u : AffineFiber (S:=X) a) : ∀ q : Slot T, Plane hm h q → Prop
  | .input i, z =>
    let A := T.marking hm (some i)
    FiniteAt u A (a.read A.a i A.b + z.val)
  | .output, z => NorthAt u (T.marking hm none) z.val
  | .node N, z => NodeAt u (Seam.ofTree h N) z.x z.y

def place (z : Plane hm h q) : AffineFiber (S:=X) a :=
  embed a (Data.Moving.point (ofPlane hm h q z))

theorem matches_embed (p : Data.Moving a) (z : Plane hm h q) :
    Matches hm h (embed (S:=X) a (Data.Moving.point p)) q z ↔ describes hm h p q z := by
  cases q with
  | input i => exact finite_embed (S:=X) (T.marking hm (some i)) p _
  | output => exact north_embed (S:=X) (T.marking hm none) p _
  | node N => exact node_embed (S:=X) (Seam.ofTree h N) p _ _

theorem matches_place (z : Plane hm h q) :
    Matches hm h (place (X:=X) hm h q z) q z :=
  (matches_embed _ _ _ _ _).mpr (accepts _ _ _ _)

theorem matches_iff (u : AffineFiber (S:=X) a) (z : Plane hm h q) :
    Matches hm h u q z ↔ u = place hm h q z := by
  have k := matches_place (X:=X) hm h q z
  constructor
  · intro e
    cases q with
    | input i => exact input_unique (input hm h i) z.property e k
    | output => exact output_unique (output hm h) z.property e k
    | node N => exact node_unique ⟨z.outside,z.inside⟩ e k
  · rintro rfl
    exact k

theorem place_injective : Function.Injective (place (X:=X) hm h q) := by
  intro x y e
  have g := matches_place (X:=X) hm h q x
  have k := matches_place (X:=X) hm h q y
  rw [e] at g
  cases q with
  | input i =>
    exact Subtype.ext (add_left_cancel (FiniteAt.unique g k))
  | output => exact Subtype.ext (NorthAt.unique g k)
  | node N =>
    exact Seam.Chart.injective ((embed (S:=X) _).injective e)

def chart : Plane hm h q ↪ AffineFiber (S:=X) a :=
  ⟨place hm h q,place_injective hm h q⟩

def InChart (u : AffineFiber (S:=X) a) : Prop := ∃ z : Plane hm h q, Matches hm h u q z

def chartEquiv : Plane hm h q ≃ {u : AffineFiber (S:=X) a // InChart hm h q u} :=
  Equiv.ofBijective (fun z => ⟨place hm h q z,⟨z,matches_place hm h q z⟩⟩)
    ⟨fun _ _ e => place_injective hm h q (congrArg Subtype.val e),by
      rintro ⟨u,z,e⟩
      exact ⟨z,Subtype.ext ((matches_iff _ _ _ u z).mp e).symm⟩⟩

theorem chart_restrict (z : Plane hm h q) (f : Y ⟶ X) :
    Universal.transport f (chart hm h q z) =
      chart hm (h.push f.unop.hom.toRingHom) q (push hm h f.unop.hom.toRingHom q z) :=
  (transport_embed f (Data.Moving.point _)).trans
    (congrArg (embed (S:=Y) _) (point_eq.mpr (plane_natural hm h q z _)))

theorem in_chart_iff (p : Data.Moving a) :
    InChart hm h q (embed (S:=X) a (Data.Moving.point p)) ↔ IsUnit (test hm p q) := by
  rw [test_iff hm h q]
  exact exists_congr (fun z => matches_embed _ _ _ _ _)

theorem principal (p : Data.Moving a) (f : Y ⟶ X) :
    InChart hm (h.push f.unop.hom.toRingHom) q
      (Universal.transport f (embed (S:=X) a (Data.Moving.point p))) ↔
      IsUnit (f.unop.hom (test hm p q)) := by
  rw [transport_embed]
  exact (in_chart_iff (X:=Y) hm _ q (p.push f.unop.hom.toRingHom)).trans
    (by rw [test_push];rfl)

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
