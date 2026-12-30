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

public import LeanK6.Moduli.MarkedSpheres.RootArrows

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
variable [NeZero r] {C : Tree m} (hm : 2 ≤ m)

theorem weight_node (w : C.Weights r) (V : C.Node) :
    weightAt hm C (C.install r w) (.inr (cut V)) = (C.roots r hm w).2 V := by
  change (cut V).factor C (C.install r w) = _
  have h : (cut V).val ∈ C.vertices := V.val.property
  rw [Cut.factor,dite_eq_left h,smoothing]
  exact congrArg₂ (· / ·) (install_edge w (axis V).below) (install_edge w (axis V).above)

def select (C : Tree m) (u : Index m → Phase r) : C.Flags r :=
  (fun i => u (.inl i),fun V => u (.inr (cut V)))

theorem selected (w : C.Weights r) :
    C.select (weightAt hm C (C.install r w)) = C.roots r hm w :=
  Prod.ext (funext (fun i => tangent_characters hm w i)) (funext (weight_node hm w))

theorem fixed_injective {x : Stable m r} (e : project x = C.coord) {z g : Gauge m r}
    (a : rotate z x = x) (b : rotate g x = x)
    (h : ∀ i, weightAt hm C z i = weightAt hm C g i) : z = g := by
  obtain ⟨u,rfl⟩ := install_onto (constant_phase e a)
  obtain ⟨v,rfl⟩ := install_onto (constant_phase e b)
  have j := congrArg C.select (funext h)
  rw [selected,selected] at j
  exact congrArg (C.install r) ((C.roots r hm).injective j)

theorem fixed_onto {x : Stable m r} (e : project x = C.coord) (v : Index m → Phase r)
    (h : ∀ S : Cut m, S.val ∉ C.vertices → v (.inr S) = 1) :
    ∃ z, rotate z x = x ∧ ∀ k, weightAt hm C z k = v k := by
  obtain ⟨w,hw⟩ := (C.roots r hm).surjective (C.select v)
  refine ⟨C.install r w,fix_of_constant e (install_constant w),?_⟩
  rintro (i|S)
  · exact (tangent_characters hm w i).trans (congrArg (fun u : C.Flags r => u.1 i) hw)
  by_cases a : S.val ∈ C.vertices
  · let V := Cut.strand S a
    exact (weight_node hm w V).trans (congrArg (fun u : C.Flags r => u.2 V) hw)
  change S.factor C (C.install r w) = _
  rw [h S a,Cut.factor,dite_eq_right a]

end Tree

end LeanK6.Divisibility.Moduli
end
