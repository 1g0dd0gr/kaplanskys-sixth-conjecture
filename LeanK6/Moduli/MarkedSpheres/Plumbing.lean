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

public import LeanK6.Moduli.MarkedSpheres.Domain

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Chart
variable {C : Tree m} [NeZero r] {x : Stable m r} (c : Chart C x) (hm : 2 ≤ m)

def param : c.U ≃ₜ c.domain := (c.homeomorph hm).trans c.parametrization.symm

theorem param_first (y : c.U) : (c.param hm y).val.1 = (C.recover (forget y.val)).1 := rfl

theorem param_second (y : c.U) : (c.param hm y).val.2 = C.parameters y.val := rfl

theorem param_forget (y : c.U) : C.raising r (c.param hm y).val = C.recover (forget y.val) :=
  Tree.raising_recover (c.base_subset ⟨_,y.property,rfl⟩) _
    (fun V => (Tree.axis V).power (c.small (c.sub y.property)))

theorem param_center : (c.param hm ⟨x,c.center⟩).val = origin C := by
  have e : forget x = C.classOf :=
    Curves.injective ((coords_forget x).trans c.represents)
  refine Prod.ext ?_ ?_
  · rw [c.param_first]
    change (C.recover (forget x)).1 = _
    rw [e]
    rfl
  rw [c.param_second]
  change C.parameters x = 0
  funext V
  exact ((Tree.axis V).vanishes (c.small (c.sub c.center))).mpr (by
    rw [Tree.same_vertices ((reconstruct_coord x).trans c.represents)]
    exact V.val.property)

def adjust (a : C.Flags r) (p : C.Data) : C.Data := (p.1,fun V => (a.2 V).val.val * p.2 V)

omit [NeZero r] in
theorem adjust_smooth (a : C.Flags r) : ContDiff ℂ ⊤ (adjust a) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun V => contDiff_const.mul
    ((contDiff_apply ℂ (fun _ => ℂ) V).comp contDiff_snd))

theorem param_equivariant (a : C.Flags r) (y : c.U) :
    (c.param hm ⟨rotate (C.includeFlags r hm a) y.val,
      c.stable _ (c.include_fix hm a) _ y.property⟩).val = adjust a (c.param hm y).val := by
  refine Prod.ext ?_ ?_
  · have e := same_curve.mpr (project_rotate (C.includeFlags r hm a) y.val)
    change (C.recover (forget (rotate _ y.val))).1 = (C.recover (forget y.val)).1
    rw [e]
  change C.parameters (rotate (C.install r ((C.roots r hm).symm a)) y.val) = _
  funext V
  rw [Tree.parameters_action hm (c.small (c.sub y.property)),MulEquiv.apply_symm_apply]
  rfl

theorem param_divisor (y : c.U) (V : C.Node) :
    (c.param hm y).val.2 V = 0 ↔ V.val.val ∈ (reconstruct y.val).vertices :=
  (Tree.axis V).vanishes (c.small (c.sub y.property))

theorem param_power (y : c.U) (V : C.Node) :
    (c.param hm y).val.2 V ^ r = C.normals (forget y.val) V :=
  (Tree.axis V).power (c.small (c.sub y.property))

end Chart

end LeanK6.Divisibility.Moduli
end
