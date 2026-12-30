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

public import LeanK6.Moduli.MarkedSpheres.Crossings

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
variable {C : Tree m} [NeZero r] {x : Stable m r} (c : Chart C x)

theorem base_subset : c.base ⊆ C.locus := by
  rintro _ ⟨y,hy,rfl⟩
  exact Tree.mem_locus.mpr (c.small (c.sub hy))

def domain : Set C.Data :=
  {p | C.raising r p ∈ C.region ∧ C.plumb (C.raising r p) ∈ c.base}

theorem domain_open : IsOpen c.domain := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have h := (C.raising_smooth r).continuous.continuousAt (x:=p)
  have e := (Tree.plumb_continuous hp.1).comp (f:=C.raising r) h
  exact inter_mem (h.preimage_mem_nhds (C.region_open.mem_nhds hp.1))
    (e.preimage_mem_nhds (c.base_open.mem_nhds hp.2))

def origin (C : Tree m) : C.Data := ((C.recover C.classOf).1,0)

theorem center_eq (C : Tree m) (r : ℕ) [NeZero r] :
    C.raising r (origin C) = C.recover C.classOf := by
  refine Prod.ext rfl ?_
  rw [Tree.center_edges]
  funext V
  change (0 : ℂ) ^ r * _ = 0
  rw [zero_pow (NeZero.ne r),zero_mul]

theorem center_in : origin C ∈ c.domain := by
  unfold domain
  rw [Set.mem_ofPred,center_eq,Tree.plumb_eq (Tree.recover_mem C.locus_self),
    Tree.smooth_recover C.locus_self]
  exact ⟨Tree.recover_mem C.locus_self,c.base_center⟩

def liftData (p : c.domain) : c.space :=
  ⟨(C.plumb (C.raising r p.val),p.val.2),
    ⟨p.property.2,fun V => (Tree.normal_power p.property.1 V).symm⟩⟩

def lowerData (p : c.space) : c.domain :=
  ⟨((C.recover p.val.1).1,p.val.2),by
    have e := c.base_subset p.property.1
    unfold domain
    rw [Set.mem_ofPred,Tree.raising_recover e p.val.2 p.property.2,
      Tree.plumb_eq (Tree.recover_mem e),Tree.smooth_recover e]
    exact ⟨Tree.recover_mem e,p.property.1⟩⟩

theorem lower_lift (p : c.domain) : c.lowerData (c.liftData p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  have e : C.recover (C.plumb (C.raising r p.val)) = C.raising r p.val := C.patch.right_inv p.property.1
  change (C.recover (C.plumb (C.raising r p.val))).1 = _
  rw [e]
  rfl

theorem lift_lower (p : c.space) : c.liftData (c.lowerData p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  have e := c.base_subset p.property.1
  change C.plumb (C.raising r ((C.recover p.val.1).1,p.val.2)) = _
  rw [Tree.raising_recover e p.val.2 p.property.2]
  exact C.patch.left_inv e

end Chart

namespace Chart

variable {C : Tree m} [NeZero r] {x : Stable m r} (c : Chart C x)

def parametrization : c.domain ≃ₜ c.space where
  toFun := c.liftData
  invFun := c.lowerData
  left_inv := c.lower_lift
  right_inv := c.lift_lower
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun p => ?_)
    have h := (C.raising_smooth r).continuous.comp (continuous_subtypeVal (p:=fun z => z ∈ c.domain))
    exact ((Tree.plumb_continuous p.property.1).comp (f:=C.raising r ∘ Subtype.val) h.continuousAt).prodMk
      continuous_subtypeVal.snd.continuousAt
  continuous_invFun := by
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun p => ?_)
    have h := (Tree.recover_continuous (c.base_subset p.property.1)).comp
      (f:=fun z : c.space => z.val.1) continuous_subtypeVal.fst.continuousAt
    exact h.fst.prodMk continuous_subtypeVal.snd.continuousAt

end Chart

end LeanK6.Divisibility.Moduli
end
