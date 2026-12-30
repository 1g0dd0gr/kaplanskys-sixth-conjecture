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

public import LeanK6.Rigidity.PeripheralLoops.Paths
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.BoundaryRigidity.Peripheral

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Orbifold
open scoped unitInterval Classical



namespace Paths

def left : C(I,I) := ⟨fun t => ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
  by fun_prop⟩
def right : C(I,I) := ⟨fun t => ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,
  by fun_prop⟩

theorem left_zero : left 0 = 0 := Subtype.ext (by change (0:ℝ)/2=0;norm_num)
theorem right_one : right 1 = 1 := Subtype.ext (by change (1+(1:ℝ))/2=1;norm_num)
theorem together : left 1 = right 0 := Subtype.ext (by change (1:ℝ)/2=(1+0)/2;norm_num)

variable {X G : Type} [TopologicalSpace X] [Group G] {x y z : X}

theorem left_trans (p : Path x y) (q : Path y z) : (p.trans q) ∘ left = p := by
  funext t
  change (p.trans q) (left t) = p t
  rw [← Path.extend_apply _ (left t).property,Path.extend_trans_of_le_half _ _
    (show (left t:ℝ) ≤ 1/2 by change (t:ℝ)/2 ≤ 1/2; linarith [t.property.2]),
    show 2*(left t:ℝ) = (t:ℝ) from by change 2*((t:ℝ)/2)=_;ring,Path.extend_apply _ t.property]

theorem right_trans (p : Path x y) (q : Path y z) : (p.trans q) ∘ right = q := by
  funext t
  change (p.trans q) (right t) = q t
  rw [← Path.extend_apply _ (right t).property,Path.extend_trans_of_half_le _ _
    (show 1/2 ≤ (right t:ℝ) by change 1/2 ≤ (1+(t:ℝ))/2;linarith [t.property.1]),
    show 2*(right t:ℝ)-1 = (t:ℝ) from by change 2*((1+(t:ℝ))/2)-1=_;ring,Path.extend_apply _ t.property]

local instance : ContractibleSpace I :=
  (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩

local instance : LocallyPathConnectedSpace I :=
  (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace

variable (τ : Step X G)

def read (p : Path x y) : G := (Step.exists_flat (τ:=τ) p.continuous 0 1).choose 1

theorem read_of (p : Path x y) {f : I → G} (hf : τ.Flat p f) :
    read τ p = (f 0)⁻¹ * f 1 := by
  obtain ⟨h,k⟩ := (Step.exists_flat (τ:=τ) p.continuous 0 1).choose_spec
  have e := h.transport hf 0 1
  rw [k,inv_one,one_mul] at e
  exact e

theorem read_homotopic {p q : Path x y} (h : p.Homotopic q) : read τ p = read τ q := by
  obtain ⟨H⟩ := h
  obtain ⟨F,hF,-⟩ := Step.exists_flat (τ:=τ) H.continuous (0,0) 1
  have e (i : I) : read τ (H.eval i) = (F (i,0))⁻¹ * F (i,1) :=
    read_of τ (H.eval i) (f:=fun t => F (i,t)) (hF.comp (k:=fun t => (i,t)) (continuous_const.prodMk continuous_id))
  have l := (hF.comp (k:=fun t => (t,(0:I))) (continuous_id.prodMk continuous_const)).still H.source 0 1
  have u := (hF.comp (k:=fun t => (t,(1:I))) (continuous_id.prodMk continuous_const)).still H.target 0 1
  change F (0,0) = F (1,0) at l
  change F (0,1) = F (1,1) at u
  have a := e 0
  have b := e 1
  rw [H.eval_zero,l,u] at a
  rw [H.eval_one] at b
  exact a.trans b.symm

theorem read_cat (p : Path x y) (q : Path y z) :
    read τ (p.trans q) = read τ p * read τ q := by
  obtain ⟨f,hf,-⟩ := Step.exists_flat (τ:=τ) (p.trans q).continuous 0 1
  have a := hf.comp left.continuous
  have b := hf.comp right.continuous
  rw [left_trans] at a
  rw [right_trans] at b
  rw [read_of _ _ hf,read_of _ _ a,read_of _ _ b]
  simp only [Function.comp_apply,left_zero,right_one,together,mul_assoc,mul_inv_cancel_left]

def result {x y : X} (p : atPoint x ⟶ atPoint y) : G :=
  Quotient.lift (read τ) (fun _ _ => read_homotopic τ) (show Path.Homotopic.Quotient x y from p)

theorem result_walk (p : Path x y) : result τ (walk p) = read τ p := rfl

theorem result_comp (p : atPoint x ⟶ atPoint y) (q : atPoint y ⟶ atPoint z) :
    result τ (p ≫ q) = result τ p * result τ q := by
  obtain ⟨p,rfl⟩ := walk_surjective x y p
  obtain ⟨q,rfl⟩ := walk_surjective y z q
  rw [← walk_trans,result_walk,result_walk,result_walk,read_cat]

def representation (x : X) : Based x →* G where
  toFun p := result τ p
  map_one' := by
    have h := result_comp τ (𝟙 (atPoint x)) (𝟙 (atPoint x))
    rw [Category.id_comp] at h
    exact mul_left_cancel ((mul_one _).trans h).symm
  map_mul' p q := result_comp τ p q

end Paths

end LeanK6.Divisibility.BoundaryRigidity.Peripheral
end
