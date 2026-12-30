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

public import LeanK6.Rigidity.Pentagon.Comb

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

variable {a : ℕ}

theorem graft_right (J : Join m 1 m a) (p : Stable m r) (q : Stable 1 r) :
    J.graft p q = p := by
  have out (i : Fin m) : J.out i = i := by
    apply Fin.ext
    rw [Join.out_val]
    split_ifs <;> omega
  apply Subtype.ext
  funext i j k
  rw [Join.graft_val,Join.ratio]
  split
  · rename_i h
    have ik : i = k := by simp only [mem_run] at h; omega
    subst k
    rw [stable_self p]
    split
    · exact stable_self q _ _
    · rw [ite_eq_left rfl]
  · rw [out,out,out]

theorem graft_left (J : Join 1 m m 0) (p : Stable 1 r) (q : Stable m r) :
    J.graft p q = q := by
  have all (i : Fin m) : i ∈ run m 0 m := mem_run.mpr (by omega)
  have into (i : Fin m) : J.into i = i := by
    apply Fin.ext
    rw [J.into_run (all i),Nat.sub_zero]
  apply Subtype.ext
  funext i j k
  rw [Join.graft_val,Join.ratio,ite_eq_left ⟨all i,all k⟩,ite_eq_left (all j),into,into,into]

def unit (r : ℕ) [NeZero r] : Labelled 1 r := Spheres.lifted (Inward.vertex r 1)

theorem glue_right (J : Join m 1 m a) (p : Labelled m r) :
    J.glue p (unit r) = p := by
  have : Nonempty (Univ m) := ⟨Univ.base m⟩
  obtain ⟨x,hx⟩ := (chamber_connected (m:=m) (r:=r)).nonempty
  have e := (paving m r).lift_unique (Labelled.isCoveringMap (m:=m) (r:=r))
    (J.glue_continuous.comp (continuous_id.prodMk (continuous_const (y:=unit r))))
    continuous_id (fun y => by
      change (J.glue y (unit r)).proj = y.proj
      rw [J.glue_proj,graft_right]) (x₀:=Spheres.lifted x) (by
      change J.glue (Spheres.lifted x) (Spheres.lifted (Inward.vertex r 1)) = Spheres.lifted x
      rw [J.glue_lifted hx (Inward.vertex_chamber _),graft_right])
  exact congrFun e p

theorem glue_left (J : Join 1 m m 0) (p : Labelled m r) :
    J.glue (unit r) p = p := by
  have : Nonempty (Univ m) := ⟨Univ.base m⟩
  obtain ⟨x,hx⟩ := (chamber_connected (m:=m) (r:=r)).nonempty
  have e := (paving m r).lift_unique (Labelled.isCoveringMap (m:=m) (r:=r))
    (J.glue_continuous.comp ((continuous_const (y:=unit r)).prodMk continuous_id))
    continuous_id (fun y => by
      change (J.glue (unit r) y).proj = y.proj
      rw [J.glue_proj,graft_left]) (x₀:=Spheres.lifted x) (by
      change J.glue (Spheres.lifted (Inward.vertex r 1)) (Spheres.lifted x) = Spheres.lifted x
      rw [J.glue_lifted (Inward.vertex_chamber _) hx,graft_left])
  exact congrFun e p

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
