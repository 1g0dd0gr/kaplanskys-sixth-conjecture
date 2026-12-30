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

public import LeanK6.Moduli.MarkedSpheres.LocalLabels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Harmonic.Line
open scoped ContDiff

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {C : Tree m}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : E}
variable {x : E → Stable m r}

def Tree.coordinates (C : Tree m) (y : Stable m r) : C.Data :=
  ((C.recover (forget y)).1,C.parameters y)

theorem Tree.project_data {y : Stable m r} (h : y ∈ C.vicinity) :
    C.raising r (C.coordinates y) = C.recover (forget y) :=
  raising_recover (mem_locus.mpr h) _ (fun V => (axis V).power h)

structure Regular (C : Tree m) (x : E → Stable m r) (u : E) : Prop where
  vicinity : x u ∈ C.vicinity
  continuous : ContinuousAt x u
  coordinates : ContDiffAt ℂ ω (C.coordinates ∘ x) u

namespace Regular

theorem near (h : Regular C x u) : ∀ᶠ z in 𝓝 u, x z ∈ C.vicinity :=
  h.continuous.eventually (C.vicinity_open.mem_nhds h.vicinity)

theorem data (h : Regular C x u) :
    ContDiffAt ℂ ω (fun z => C.recover (forget (x z))) u := by
  apply ((C.raising_smooth r).contDiffAt.comp u h.coordinates).congr_of_eventuallyEq
  filter_upwards [h.near] with z hz
  exact (Tree.project_data hz).symm

theorem node (h : Regular C x u) (V : C.Node) :
    ContDiffAt ℂ ω (fun z => C.parameters (x z) V) u :=
  contDiffAt_pi.mp h.coordinates.snd V

theorem value_base (h : Regular C x u) {i k j : Fin m} (e : (forget (x u)).coords i k j ≠ OnePoint.infty) :
    ContDiffAt ℂ ω (fun z => value ((forget (x z)).coords i k j)) u := by
  have a := Tree.mem_locus.mpr h.vicinity
  have b := Tree.read_regular (i:=i) (k:=k) (j:=j) (Tree.recover_mem a)
    (by rw [Tree.plumb_eq (Tree.recover_mem a),Tree.smooth_recover a];exact e)
  apply (b.comp u h.data).congr_of_eventuallyEq
  filter_upwards [h.near] with z hz
  exact congrArg (fun q : Curves m => value (q.coords i k j))
    (show C.plumb (C.recover (forget (x z))) = _ from C.patch.left_inv (Tree.mem_locus.mpr hz)).symm

theorem quotient_base (h : Regular C x u) {A B : Distance m} (d : A.Inside B (forget (x u))) :
    ContDiffAt ℂ ω (fun z => A.quotientValue B (forget (x z))) u :=
  (h.value_base (mem_support.mp (d (A.fork _).right))).sub
    (h.value_base (mem_support.mp (d (A.fork _).left)))

end Regular

end LeanK6.Divisibility.Moduli
end
