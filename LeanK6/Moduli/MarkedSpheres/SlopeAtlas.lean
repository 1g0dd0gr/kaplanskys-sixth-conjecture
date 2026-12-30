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

public import LeanK6.Moduli.MarkedSpheres.Slopes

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

theorem value_smooth {f : E → OnePoint ℂ} (hf : Holo f u)
    (c : ContinuousAt f u) (fin : f u ≠ OnePoint.infty) :
    ContDiffAt ℂ ω (fun z => value (f z)) u := by
  obtain ⟨s,h⟩ := hf
  have e : her (0,1) (lft (f u)) ≠ 0 := by rw [her_unit fin]; exact one_ne_zero
  apply (h.chi_smooth e).neg.congr_of_eventuallyEq
  filter_upwards [c.eventually_ne fin] with z hz using chi_unit hz

def RegularSlopes (x : E → Stable m r) (u : E) : Prop :=
  ∀ i k j, Holo (fun z => (x z).val i k j) u

namespace RegularSlopes
variable (h : RegularSlopes x u) (c : ContinuousAt x u)
include h c

omit [NeZero r] in
theorem affine {i k j : Fin m} (e : (x u).val i k j ≠ OnePoint.infty) :
    ContDiffAt ℂ ω (fun z => value ((x z).val i k j)) u :=
  value_smooth (h i k j) ((coord_continuous i k j).continuousAt.comp c) e

theorem base {i k j : Fin m} (e : (forget (x u)).coords i k j ≠ OnePoint.infty) :
    ContDiffAt ℂ ω (fun z => value ((forget (x z)).coords i k j)) u := by
  rw [coords_forget,project_finite] at e
  have d := (h.affine c e).pow r
  apply (contDiffAt_const (c:=(sign i k / sign i j : ℂˣ).val) |>.mul d).congr_of_eventuallyEq
  filter_upwards [((coord_continuous i k j).continuousAt.comp c).eventually_ne e] with z hz
  change (x z).val i k j ≠ OnePoint.infty at hz
  rw [coords_forget,project,← coe_value hz,power_coe,scale_coe,value_coe,value_coe]

theorem regular (v : x u ∈ C.vicinity) : Regular C x u := by
  refine ⟨v,c,?_⟩
  have m := Tree.mem_locus.mpr v
  have s : ContDiffAt ℂ ω (fun z => (C.recover (forget (x z))).1) u :=
    contDiffAt_pi.mpr fun i => h.base c
      (Tree.locus_finite m (Tree.anchors i.1) i.2.property.1.1)
  have t : ContDiffAt ℂ ω (fun z => C.parameters (x z)) u :=
    contDiffAt_pi.mpr fun V => contDiffAt_const.mul (h.affine c ((Tree.axis V).finite_at v))
  exact s.prodMk t

end RegularSlopes

theorem regular_iff (v : x u ∈ C.vicinity) (c : ContinuousAt x u) :
    Regular C x u ↔ RegularSlopes x u :=
  ⟨fun h => h.slopes,fun h => h.regular c v⟩

theorem Regular.change {D : Tree m} (h : Regular C x u) (d : x u ∈ D.vicinity) :
    Regular D x u := (regular_iff d h.continuous).mpr h.slopes

end LeanK6.Divisibility.Moduli
end
