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

public import LeanK6.Rigidity.Boundary.Interior
public import LeanK6.Rigidity.PeriodMaps.RawIncidence
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Topology Filter
open PowerSumCurve
open scoped unitInterval

open Pentagon Harmonic.RealChambers

variable {r : ℕ} [NeZero r]

theorem graft_ea (J : Join 3 2 4 0) (t : I) :
    four (J.graft (Spheres.edge r t) (pair r)).val =
      (coord r 0,coord r 0,coord r (1-t),coord r (1-t)) := by
  simp only [four,Join.graft_val,Join.ratio,mem_run]
  norm_num
  exact ⟨left_value _ (0:Fin 3) 1,left_value _ (0:Fin 3) 2,edge_value _,edge_value _⟩

theorem graft_ab (J : Join 3 2 4 1) (t : I) :
    four (J.graft (Spheres.edge r t) (pair r)).val =
      (coord r 1,coord r (1-t),coord r (1-t),coord r 0) := by
  simp only [four,Join.graft_val,Join.ratio,mem_run]
  norm_num
  exact ⟨right_value _ (0:Fin 3) 1 (by decide),edge_value _,edge_value _,left_value _ (1:Fin 3) 2⟩

theorem graft_bc (J : Join 3 2 4 2) (t : I) :
    four (J.graft (Spheres.edge r t) (pair r)).val =
      (coord r (1-t),coord r (1-t),coord r 1,coord r 1) := by
  simp only [four,Join.graft_val,Join.ratio,mem_run]
  norm_num
  exact ⟨edge_value _,edge_value _,right_value _ (0:Fin 3) 2 (by decide),right_value _ (1:Fin 3) 2 (by decide)⟩

theorem graft_cd (J : Join 2 3 4 0) (t : I) :
    four (J.graft (pair r) (Spheres.edge r t)).val =
      (coord r (1-t),coord r 0,coord r 0,coord r 0) := by
  simp only [four,Join.graft_val,Join.ratio,mem_run]
  norm_num
  exact ⟨edge_value _,left_value _ (0:Fin 2) 1,left_value _ (0:Fin 2) 1,left_value _ (0:Fin 2) 1⟩

theorem graft_de (J : Join 2 3 4 1) (t : I) :
    four (J.graft (pair r) (Spheres.edge r t)).val =
      (coord r 1,coord r 1,coord r 1,coord r (1-t)) := by
  simp only [four,Join.graft_val,Join.ratio,mem_run]
  norm_num
  exact ⟨right_value _ (0:Fin 2) 1 (by decide),right_value _ (0:Fin 2) 1 (by decide),
    right_value _ (0:Fin 2) 1 (by decide),edge_value _⟩

theorem fill_ea (s : I) : fill r (ea s) = (chambers r).pentagon (ea s) := by
  rw [side_ea]
  change _ = glued r (t:=3) (s:=2) (a:=0) (by decide) (by decide)
    (lifted (Spheres.edge r (parameter 0 s))) (lifted (pair r))
  rw [glued_eq r _ _ (by decide),Join.glue_lifted _ (edge_chamber _) pair_chamber]
  apply fill_eq _ _ (Join.graft_chamber _ (edge_chamber _) pair_chamber)
  have c : ((parameter 0 s : I):ℝ) = 1 - b (ea s) := rfl
  obtain ⟨hu,hv⟩ := (collisions s).2.2.2.2
  rw [graft_ea,data,c,hu,hv,(Pentagon.ratios s).2.2.2.2,one_mul,sub_sub_cancel,sub_self]

theorem fill_ab (s : I) : fill r (ab s) = (chambers r).pentagon (ab s) := by
  rw [side_ab]
  change _ = glued r (t:=3) (s:=2) (a:=1) (by decide) (by decide)
    (lifted (Spheres.edge r (parameter 1 s))) (lifted (pair r))
  rw [glued_eq r _ _ (by decide),Join.glue_lifted _ (edge_chamber _) pair_chamber]
  apply fill_eq _ _ (Join.graft_chamber _ (edge_chamber _) pair_chamber)
  have c : ((parameter 1 s : I):ℝ) = v (ab s) := rfl
  have d := (incidence (ab s)).2
  rw [(collisions s).1,sub_zero,mul_one] at d
  rw [graft_ab,data,c,(collisions s).1,sub_zero,(Pentagon.ratios s).1,zero_mul,d]

theorem fill_bc (s : I) : fill r (bc s) = (chambers r).pentagon (bc s) := by
  rw [side_bc]
  change _ = glued r (t:=3) (s:=2) (a:=2) (by decide) (by decide)
    (lifted (Spheres.edge r (parameter 2 s))) (lifted (pair r))
  rw [glued_eq r _ _ (by decide),Join.glue_lifted _ (edge_chamber _) pair_chamber]
  apply fill_eq _ _ (Join.graft_chamber _ (edge_chamber _) pair_chamber)
  have c : ((parameter 2 s : I):ℝ) = u (bc s) := rfl
  obtain ⟨ha,hb⟩ := (Pentagon.ratios s).2.1
  rw [graft_bc,data,c,(collisions s).2.1,ha,hb,one_mul]

theorem fill_cd (s : I) : fill r (cd s) = (chambers r).pentagon (cd s) := by
  rw [side_cd]
  change _ = glued r (t:=2) (s:=3) (a:=0) (by decide) (by decide)
    (lifted (pair r)) (lifted (Spheres.edge r (parameter 3 s)))
  rw [glued_eq r _ _ (by decide),Join.glue_lifted _ pair_chamber (edge_chamber _)]
  apply fill_eq _ _ (Join.graft_chamber _ pair_chamber (edge_chamber _))
  have c : ((parameter 3 s : I):ℝ) = u (cd s) := rfl
  rw [graft_cd,data,c,(collisions s).2.2.1,sub_self,(Pentagon.ratios s).2.2.1,mul_zero]

theorem fill_de (s : I) : fill r (de s) = (chambers r).pentagon (de s) := by
  have rev (t : I) : (chambers r).rot ((chambers r).chamber t) =
      (chambers r).chamber (unitInterval.symm t) := by
    simpa only [unitInterval.symm_symm] using (chambers r).chamber_rot (unitInterval.symm t)
  rw [side_de,rev]
  change _ = glued r (t:=2) (s:=3) (a:=1) (by decide) (by decide)
    (lifted (pair r)) (lifted (Spheres.edge r (unitInterval.symm (parameter 4 s))))
  rw [glued_eq r _ _ (by decide),Join.glue_lifted _ pair_chamber (edge_chamber _)]
  apply fill_eq _ _ (Join.graft_chamber _ pair_chamber (edge_chamber _))
  have c : ((parameter 4 s : I):ℝ) = a (de s) := rfl
  obtain ⟨hu,hv⟩ := (collisions s).2.2.2.1
  rw [graft_de,data,unitInterval.coe_symm_eq,c,sub_sub_cancel,hu,hv,sub_zero,
    (Pentagon.ratios s).2.2.2.1,mul_one]

open LeanK6.PeriodMaps.Family

/-- The continuous lift on the closed pentagon restricts to the clutching map on each
edge, including the corners. -/
theorem fill_road (i : Fin 5) (t : I) :
    fill r ((road i).2.2 t) = (chambers r).pentagon ((road i).2.2 t) := by
  fin_cases i
  · exact fill_ea _
  · exact fill_ab _
  · exact fill_bc _
  · exact fill_cd _
  · exact fill_de _

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
