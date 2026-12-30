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

public import LeanK6.Moduli.MarkedSpheres.Incidence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable (C : Tree m) (hm : 2 ≤ m) (r : ℕ)

def transform (hm : 2 ≤ m) : C.Weights r →* C.Weights r where
  toFun w := (fun S => if h : S.val = univ then w.1 S else w.1 S / w.1 (C.parent ⟨S,h⟩),
    fun i => (w.2 i * w.1 (C.leaf hm i))⁻¹)
  map_one' := by
    apply Prod.ext
    · funext S
      by_cases h : S.val = univ <;> simp [h]
    funext i
    simp
  map_mul' w v := by
    apply Prod.ext
    · funext S
      by_cases h : S.val = univ
      · simp [h]
      simp [h,div_mul_div_comm]
    funext i
    simp only [Prod.fst_mul,Prod.snd_mul,Pi.mul_apply]
    rw [mul_mul_mul_comm,mul_inv]

variable {r} {C}

theorem transform_root (w : C.Weights r) :
    (C.transform r hm w).1 (C.top hm) = w.1 (C.top hm) := by
  simp [transform,top]

theorem transform_node (w : C.Weights r) (S : C.Node) :
    (C.transform r hm w).1 S.val = w.1 S.val / w.1 (C.parent S) := by
  simp [transform,S.property]

theorem transform_leaf (w : C.Weights r) (i : Fin m) :
    (C.transform r hm w).2 i = (w.2 i * w.1 (C.leaf hm i))⁻¹ := rfl

theorem transform_injective : Function.Injective (C.transform r hm) := by
  intro u v eq
  have equal : u.1 = v.1 := by
    by_contra hn
    obtain ⟨S,hS⟩ := Function.ne_iff.mp hn
    let F : Finset C.Vertex := univ.filter fun S => u.1 S ≠ v.1 S
    obtain ⟨T,ht,maximal⟩ := exists_max_image F (fun V => V.val.card)
      ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩⟩
    have ne := (mem_filter.mp ht).2
    have e := congrFun (congrArg Prod.fst eq) T
    by_cases h : T.val = univ
    · have t : T = C.top hm := Subtype.ext h
      rw [t,transform_root,transform_root] at e
      rw [t] at ne
      exact ne e
    let W : C.Node := ⟨T,h⟩
    have par : u.1 (C.parent W) = v.1 (C.parent W) := by
      by_contra bad
      exact (not_lt.mpr (maximal _ (mem_filter.mpr ⟨mem_univ _,bad⟩)))
        (card_lt_card (C.parent_above W))
    change (C.transform r hm u).1 W.val = (C.transform r hm v).1 W.val at e
    rw [transform_node,transform_node,par,div_left_inj] at e
    exact ne e
  refine Prod.ext equal (funext fun i => ?_)
  have h : (C.transform r hm u).2 i = (C.transform r hm v).2 i := congrFun (congrArg Prod.snd eq) i
  rw [transform_leaf,transform_leaf,equal,inv_inj,mul_left_inj] at h
  exact h

variable [NeZero r]

def meridians (C : Tree m) (r : ℕ) [NeZero r] (hm : 2 ≤ m) : C.Weights r ≃* C.Weights r :=
  MulEquiv.ofBijective (C.transform r hm) ⟨transform_injective hm,
    Finite.surjective_of_injective (transform_injective hm)⟩

end Tree

end LeanK6.Divisibility.Moduli
end
