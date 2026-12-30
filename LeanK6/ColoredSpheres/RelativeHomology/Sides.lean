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

public import LeanK6.ColoredSpheres.RelativeHomology.Blowup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! The two blown-up sides retain exactly the missing four-point
parameter, and the ea side reverses the ratio b. All five paths run
from 0 to 1 in the induced four-point coordinates. -/
noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace LeanK6.PeriodMaps.Pentagon
set_option maxHeartbeats 500000

theorem collisions (s : I) :
    u (ab s) = 0 ∧ u (bc s) = v (bc s) ∧ v (cd s) = 1 ∧
    (u (de s) = 0 ∧ v (de s) = 0) ∧ (u (ea s) = 1 ∧ v (ea s) = 1) := by
  have hx (z w : Point) : X (edge z w s) = (1 - (s:ℝ)) * X z + (s:ℝ) * X w := rfl
  have hy (z w : Point) : Y (edge z w s) = (1 - (s:ℝ)) * Y z + (s:ℝ) * Y w := rfl
  have hab : X (ab s) = 0 := by rw [ab,hx]; norm_num [X,x₀,x₄]
  have hbc : Z (bc s) = 0 := by
    rw [Z,bc,hx,hy]; norm_num [X,Y,x₁,x₂]; ring
  have hcd : Y (cd s) = 0 := by rw [cd,hy]; norm_num [Y,x₄,x₃]
  have hde : r (de s) = 0 := by rw [r,de,hy]; norm_num [Y,x₀,x₁]; ring
  have hea : l (ea s) = 0 := by rw [l,ea,hx]; norm_num [X,x₂,x₃]; ring
  refine ⟨?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · simp only [u,A,hab,zero_mul,zero_div]
  · simp only [u,v,B,hbc,zero_mul,add_zero]
  · rw [v,div_eq_iff (D_pos _).ne',D,C,hcd,zero_mul,add_zero,one_mul]
  · simp only [u,A,hde,mul_zero,zero_div]
  · simp only [v,A,B,hde,mul_zero,add_zero,zero_div]
  · rw [u,div_eq_iff (D_pos _).ne',D,B,C,hea,mul_zero,zero_mul,mul_zero,add_zero,add_zero,one_mul]
  · rw [v,div_eq_iff (D_pos _).ne',D,C,hea,mul_zero,add_zero,one_mul]

theorem ratios (s : I) :
    a (ab s) = 0 ∧ (a (bc s) = 1 ∧ b (bc s) = 1) ∧ b (cd s) = 0 ∧
    b (de s) = 1 ∧ a (ea s) = 1 := by
  have hx (z w : Point) : X (edge z w s) = (1 - (s:ℝ)) * X z + (s:ℝ) * X w := rfl
  have hy (z w : Point) : Y (edge z w s) = (1 - (s:ℝ)) * Y z + (s:ℝ) * Y w := rfl
  have hab : X (ab s) = 0 := by rw [ab,hx]; norm_num [X,x₀,x₄]
  have hbc : Z (bc s) = 0 := by
    rw [Z,bc,hx,hy]; norm_num [X,Y,x₁,x₂]; ring
  have hcd : Y (cd s) = 0 := by rw [cd,hy]; norm_num [Y,x₄,x₃]
  have hde : r (de s) = 0 := by rw [r,de,hy]; norm_num [Y,x₀,x₁]; ring
  have hea : l (ea s) = 0 := by rw [l,ea,hx]; norm_num [X,x₂,x₃]; ring
  refine ⟨?_,⟨?_,?_⟩,?_,?_,?_⟩
  · simp only [a,hab,zero_div]
  · rw [a,div_eq_iff (L_pos _).ne',L,hbc,zero_mul,add_zero,one_mul]
  · rw [b,div_eq_iff (R_pos _).ne',R,hbc,zero_mul,add_zero,one_mul]
  · simp only [b,hcd,zero_div]
  · rw [b,div_eq_iff (R_pos _).ne',R,hde,mul_zero,add_zero,one_mul]
  · rw [a,div_eq_iff (L_pos _).ne',L,hea,mul_zero,add_zero,one_mul]

def interval {p q : Point} (h : Path p q) (f : Point → ℝ)
    (hf : Continuous f) (hm : ∀ x, f x ∈ I) (hp : f p = 0) (hq : f q = 1) :
    Path (0 : I) 1 where
  toFun s := ⟨f (h s),hm _⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; exact (congrArg f h.source).trans hp
  target' := by apply Subtype.ext; exact (congrArg f h.target).trans hq

theorem u_mem (p : Point) : u p ∈ I := by
  obtain ⟨i,j,k,_⟩ := box p
  exact ⟨i,j.trans k⟩

theorem v_mem (p : Point) : v p ∈ I := by
  obtain ⟨i,j,k,_⟩ := box p
  exact ⟨i.trans j,k⟩

def parameter : Fin 5 → Path (0 : I) 1
  | 0 => interval ea (fun z => 1 - b z) (continuous_const.sub continuous_chart.2.2.2)
      (fun z => by obtain ⟨i,j⟩ := (box z).2.2.2.2; exact ⟨by linarith,by linarith⟩)
      (by norm_num [b,R,Y,X,Z,r,x₂]) (by norm_num [b,R,Y,X,Z,r,x₃])
  | 1 => interval ab v continuous_chart.2.1 v_mem
      (by norm_num [v,D,A,B,C,Z,X,Y,l,r,x₀]) (by norm_num [v,D,A,B,C,Z,X,Y,l,r,x₄])
  | 2 => interval bc u continuous_chart.1 u_mem
      (by norm_num [u,D,A,B,C,Z,X,Y,l,r,x₁]) (by norm_num [u,D,A,B,C,Z,X,Y,l,r,x₂])
  | 3 => interval cd u continuous_chart.1 u_mem
      (by norm_num [u,D,A,B,C,Z,X,Y,l,r,x₄]) (by norm_num [u,D,A,B,C,Z,X,Y,l,r,x₃])
  | 4 => interval de a continuous_chart.2.2.1 (fun z => (box z).2.2.2.1)
      (by norm_num [a,L,X,Y,Z,l,x₀]) (by norm_num [a,L,X,Y,Z,l,x₁])

def standard : Path (0 : I) 1 where
  toFun s := s
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

theorem parameter_eq (i : Fin 5) : Path.Homotopic (parameter i) standard := by
  letI : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

end LeanK6.PeriodMaps.Pentagon

