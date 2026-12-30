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

public import LeanK6.Moduli.MarkedSpheres.Characters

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
variable {C : Tree m} (hm : 2 ≤ m)

abbrev Flags (C : Tree m) (r : ℕ) :=
  (Option (Fin m) → Phase r) × (C.Node → Phase r)

def readFlags (C : Tree m) (r : ℕ) (hm : 2 ≤ m) : C.Weights r ≃* C.Flags r where
  toFun w := (fun i => i.elim (w.1 (C.top hm)) w.2,fun S => w.1 S.val)
  invFun u := (fun S => if h : S.val = univ then u.1 none else u.2 ⟨S,h⟩,
    fun i => u.1 (some i))
  left_inv w := by
    apply Prod.ext
    · funext S
      by_cases h : S.val = univ
      · have t : S = C.top hm := Subtype.ext h
        subst S
        simp [top]
      simp [h]
    rfl
  right_inv u := by
    apply Prod.ext
    · funext i
      cases i <;> simp [top]
    funext S
    simp [S.property]
  map_mul' w v := by
    apply Prod.ext
    · funext i
      cases i <;> rfl
    rfl

variable [NeZero r] {p : Labelled m r}

def roots (C : Tree m) (r : ℕ) [NeZero r] (hm : 2 ≤ m) : C.Weights r ≃* C.Flags r :=
  (C.meridians r hm).trans (C.readFlags r hm)

theorem outer (w : C.Weights r) : (C.roots r hm w).1 none = w.1 (C.top hm) :=
  transform_root hm w

theorem marked (w : C.Weights r) (i : Fin m) :
    (C.roots r hm w).1 (some i) = (w.2 i * w.1 (C.leaf hm i))⁻¹ := rfl

theorem smoothing (w : C.Weights r) (S : C.Node) :
    (C.roots r hm w).2 S = w.1 S.val / w.1 (C.parent S) :=
  transform_node hm w S

def flagInertia (hm : 2 ≤ m) (e : project p.proj = C.coord) :
    MulAction.stabilizer (Twisted m r) p ≃* C.Flags r :=
  (atLabel e).symm.trans (C.roots r hm)

theorem flagInertia_apply (e : project p.proj = C.coord) (w : C.Weights r) :
    flagInertia hm e (atLabel e w) = C.roots r hm w :=
  congrArg (C.roots r hm) ((atLabel e).symm_apply_apply w)

theorem flags_of_turns (e : project p.proj = C.coord) {t : Twisted m r} (w : C.Weights r)
    (fix : t • p = p) (tw : turns m r t = C.install r w) :
    flagInertia hm e ⟨t,fix⟩ = C.roots r hm w := by
  have eq : (⟨t,fix⟩ : MulAction.stabilizer (Twisted m r) p) = atLabel e w := by
    exact Subtype.ext (lift_unique (p:=p) (tw.trans (atLabel_turns e w).symm)
      (fix.trans (MulAction.mem_stabilizer_iff.mp (atLabel e w).property).symm))
  rw [eq,flagInertia_apply]

end Tree

end LeanK6.Divisibility.Moduli
end
