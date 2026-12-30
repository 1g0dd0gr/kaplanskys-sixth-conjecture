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

public import LeanK6.Moduli.MarkedSpheres.Patch
public import LeanK6.Moduli.MarkedSpheres.Uniform

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C : Tree m} {p : C.Data}

def gap (f : C.Shape) (V : C.Node) : ℂ :=
  spot f (C.parent V) (other V) - spot f (C.parent V) (first V.val)

def raising (C : Tree m) (r : ℕ) (d : C.Data) : C.Data :=
  (d.1,fun V => d.2 V ^ r * gap d.1 V)

theorem gap_ne (h : p ∈ C.region) (V : C.Node) : gap p.1 V ≠ 0 := by
  unfold gap
  rw [← expand_canonical p (canonical_other V),← expand_canonical p (canonical_base V)]
  exact frac_ne h (upper_fork V)

theorem raising_smooth (C : Tree m) (r : ℕ) : ContDiff ℂ ⊤ (C.raising r) := by
  refine contDiff_fst.prodMk (contDiff_pi.mpr fun V => ?_)
  exact (((contDiff_apply ℂ (fun _ => ℂ) V).comp contDiff_snd).pow r).mul
    (((spot_smooth (C.parent V) (other V)).comp contDiff_fst).sub
      ((spot_smooth (C.parent V) (first V.val)).comp contDiff_fst))

theorem normal_formula (h : p ∈ C.region) (V : C.Node) :
    C.normals (C.plumb p) V = p.2 V / gap p.1 V := by
  rw [plumb_eq h]
  change value ((smooth h).coord (first V.val) (second V.val) (other V)) = _
  rw [smooth_chart h (upper_fork V) ((C.parent_above V).1 (canonical_second V.val).1),
    value_coe,normalize,expand_difference,expand_canonical p (canonical_other V),
    expand_canonical p (canonical_base V)]
  rfl

theorem normal_power (h : C.raising r p ∈ C.region) (V : C.Node) :
    C.normals (C.plumb (C.raising r p)) V = p.2 V ^ r := by
  rw [normal_formula h]
  exact mul_div_cancel_right₀ _ (gap_ne h V)

theorem raising_recover {q : Curves m} (h : q ∈ C.locus) (u : C.Lengths)
    (e : ∀ V, u V ^ r = C.normals q V) :
    C.raising r ((C.recover q).1,u) = C.recover q := by
  refine Prod.ext rfl (funext fun V => ?_)
  change u V ^ r * gap _ _ = _
  have w : C.plumb (C.recover q) = q := C.patch.left_inv h
  rw [e,← w,normal_formula (recover_mem h),w]
  exact div_mul_cancel₀ _ (gap_ne (recover_mem h) V)

theorem center_edges (C : Tree m) : (C.recover C.classOf).2 = 0 := by
  funext V
  have e : (smooth (recover_mem C.locus_self)).coord = C.coord :=
    congrArg Curves.coords (smooth_recover C.locus_self)
  exact (smooth_closed (recover_mem C.locus_self) V).mp (by rw [same_vertices e];exact V.val.property)

end Tree

end LeanK6.Divisibility.Moduli
end
