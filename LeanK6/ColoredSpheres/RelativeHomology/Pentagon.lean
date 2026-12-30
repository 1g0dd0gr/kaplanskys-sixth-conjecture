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

public import LeanK6.Rigidity.Cohomology.Atlas.PathClasses
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5100
set_option maxHeartbeats 720000

/-! A concrete parameter pentagon for the ordered real chamber. Its
five sides are indexed by stable partitions ab, bc, cd, de, ea. -/
noncomputable section
open Set Topology Filter
open scoped unitInterval
namespace LeanK6.PeriodMaps.Pentagon
set_option maxHeartbeats 500000

def poly : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 2 ∧ z.1 + z.2 ≤ 3}

abbrev Point := ↥poly

theorem cvx : Convex ℝ poly := by
  rintro ⟨x,y⟩ ⟨hx,hx',hy,hy',hxy⟩ ⟨z,w⟩ ⟨hz,hz',hw,hw',hzw⟩ a b ha hb hab
  change 0 ≤ a*x + b*z ∧ a*x + b*z ≤ 2 ∧ 0 ≤ a*y + b*w ∧
    a*y + b*w ≤ 2 ∧ a*x + b*z + (a*y + b*w) ≤ 3
  exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hz),
    by linarith only [mul_le_mul_of_nonneg_left hx' ha,mul_le_mul_of_nonneg_left hz' hb,hab],
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hw),
    by linarith only [mul_le_mul_of_nonneg_left hy' ha,mul_le_mul_of_nonneg_left hw' hb,hab],
    by linarith only [mul_le_mul_of_nonneg_left hxy ha,mul_le_mul_of_nonneg_left hzw hb,hab]⟩

def x₀ : Point := ⟨(0,2),by norm_num [poly]⟩
def x₁ : Point := ⟨(1,2),by norm_num [poly]⟩
def x₂ : Point := ⟨(2,1),by norm_num [poly]⟩
def x₃ : Point := ⟨(2,0),by norm_num [poly]⟩
def x₄ : Point := ⟨(0,0),by norm_num [poly]⟩

def edge (z w : Point) : Path z w where
  toFun t := ⟨(1 - (t:ℝ)) • z.val + (t:ℝ) • w.val,
    cvx z.property w.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 _)⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

def de : Path x₀ x₁ := edge _ _
def bc : Path x₁ x₂ := edge _ _
def ea : Path x₂ x₃ := edge _ _
def ab : Path x₀ x₄ := edge _ _
def cd : Path x₄ x₃ := edge _ _

theorem two_roads :
    Path.Homotopic ((de.trans bc).trans ea) (ab.trans cd) := by
  letI : ContractibleSpace Point := cvx.contractibleSpace ⟨_,x₀.property⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

variable {G I₀ : Type*} [Group G] (h : Atlas.Charts Point G I₀)

theorem edge_products :
    h.T de * h.T bc * h.T ea = h.T ab * h.T cd := by
  obtain ⟨u⟩ := two_roads
  simpa only [Atlas.Charts.read_trans] using h.hom u

end LeanK6.PeriodMaps.Pentagon

