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

public import LeanK6.Moduli.MarkedSpheres.Stabilizer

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
variable {C : Tree m} {S : Cluster m} {i j : Fin m} {x : Stable m r}

theorem install_edge (w : C.Weights r) (f : C.Fork S i j) :
    (C.install r w).val i j = w.1 ⟨S,f.vertex⟩ := by
  have h := f.join_eq
  subst S
  simp only [install,MonoidHom.coe_mk,OneHom.coe_mk,dite_eq_left f.ne]

theorem install_frame (w : C.Weights r) (i : Fin m) :
    (C.install r w).val i i = w.2 i := by
  simp [install]

theorem install_injective : Function.Injective (C.install r) := by
  intro w v eq
  have same (i j : Fin m) := congrArg (fun g : Gauge m r => g.val i j) eq
  apply Prod.ext
  · funext S
    obtain ⟨i,j,f⟩ := C.at_vertex S.property
    exact (install_edge w f).symm.trans ((same i j).trans (install_edge v f))
  funext i
  exact (install_frame w i).symm.trans ((same i i).trans (install_frame v i))

theorem install_constant (w : C.Weights r) : ByComponent C (C.install r w) := by
  intro S i j a b f g
  exact (install_edge w f).trans (install_edge w g).symm

theorem install_onto {g : Gauge m r} (h : ByComponent C g) : ∃ w : C.Weights r, C.install r w = g := by
  choose i j f using fun S : C.Vertex => C.at_vertex S.property
  let w : C.Weights r := (fun S => g.val (i S) (j S),fun k => g.val k k)
  refine ⟨w,Subtype.ext (funext fun a => funext fun b => ?_)⟩
  by_cases ne : a = b
  · subst b
    exact install_frame w a
  have d := C.fork ne
  exact (install_edge w d).trans (h (f ⟨_,d.vertex⟩) d)

variable [NeZero r]

def toInertia (e : project x = C.coord) :
    C.Weights r →* MulAction.stabilizer (Gauge m r) x :=
  (C.install r).codRestrict _ fun w => (stabilizes e _).mpr (install_constant w)

def inertia (e : project x = C.coord) : C.Weights r ≃* MulAction.stabilizer (Gauge m r) x :=
  MulEquiv.ofBijective (toInertia e) (by
    refine ⟨fun _ _ eq => install_injective (congrArg Subtype.val eq),fun g => ?_⟩
    obtain ⟨w,hw⟩ := install_onto ((stabilizes e g.val).mp g.property)
    exact ⟨w,Subtype.ext hw⟩)

def atLabel {p : Labelled m r} (e : project p.proj = C.coord) :
    C.Weights r ≃* MulAction.stabilizer (Twisted m r) p :=
  (inertia e).trans (stabilizerEquiv p).symm

theorem atLabel_turns {p : Labelled m r} (e : project p.proj = C.coord) (w : C.Weights r) :
    turns m r (atLabel e w).val = C.install r w :=
  congrArg Subtype.val ((stabilizerEquiv p).apply_symm_apply (inertia e w))

end Tree

end LeanK6.Divisibility.Moduli
end
