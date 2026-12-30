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

public import LeanK6.Rigidity.HarmonicForms.OrbitGerms
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Rotations

variable {V W X Y : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℂ V] [NormedSpace ℂ W]

def block (u : V ≃ₗᵢ[ℂ] V) (v : W ≃ₗᵢ[ℂ] W) :
    WithLp 2 (V × W) ≃ₗᵢ[ℂ] WithLp 2 (V × W) where
  toFun z := WithLp.toLp 2 (u z.fst,v z.snd)
  invFun z := WithLp.toLp 2 (u.symm z.fst,v.symm z.snd)
  left_inv z := by
    simp only [WithLp.toLp_fst,WithLp.toLp_snd,LinearIsometryEquiv.symm_apply_apply]
    rfl
  right_inv z := by
    simp only [WithLp.toLp_fst,WithLp.toLp_snd,LinearIsometryEquiv.apply_symm_apply]
    rfl
  map_add' x y := by
    change WithLp.toLp 2 (u (x.fst + y.fst),v (x.snd + y.snd)) = _
    rw [map_add,map_add]
    rfl
  map_smul' r z := by
    change WithLp.toLp 2 (u (r • z.fst),v (r • z.snd)) = _
    rw [map_smul,map_smul]
    rfl
  norm_map' z := by
    rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2,WithLp.toLp_fst,WithLp.toLp_snd]
    change Real.sqrt (‖u z.fst‖^2 + ‖v z.snd‖^2) = _
    rw [u.norm_map,v.norm_map]

variable {c : V → X} {d : W → Y} {r s : ℝ} (R : Rotations ℂ c r) (S : Rotations ℂ d s)

omit [NormedSpace ℂ V] [NormedSpace ℂ W] in
theorem factors {x : WithLp 2 (V × W)} (hx : x ∈ ball 0 (min r s)) :
    x.fst ∈ ball (0 : V) r ∧ x.snd ∈ ball (0 : W) s := by
  rw [mem_ball_zero_iff] at hx
  exact ⟨mem_ball_zero_iff.mpr ((WithLp.norm_fst_le _ _).trans_lt (lt_min_iff.mp hx).1),
    mem_ball_zero_iff.mpr ((WithLp.norm_snd_le _ _).trans_lt (lt_min_iff.mp hx).2)⟩

def product : Rotations ℂ (fun z : WithLp 2 (V × W) => (c z.fst,d z.snd)) (min r s) where
  G := R.G × S.G
  turn a := block (R.turn a.1) (S.turn a.2)
  unit z := by
    change WithLp.toLp 2 (R.turn 1 z.fst,S.turn 1 z.snd) = z
    rw [R.unit,S.unit]
    rfl
  mul a b z := by
    change WithLp.toLp 2 (R.turn (a.1*b.1) z.fst,S.turn (a.2*b.2) z.snd) = _
    rw [R.mul,S.mul]
    rfl
  faithful := by
    intro a b e
    refine Prod.ext (R.faithful (LinearIsometryEquiv.ext fun x => ?_))
      (S.faithful (LinearIsometryEquiv.ext fun y => ?_))
    · exact congrArg WithLp.fst (DFunLike.congr_fun e (WithLp.toLp 2 (x,0)))
    · exact congrArg WithLp.snd (DFunLike.congr_fun e (WithLp.toLp 2 (0,y)))
  fixed a z hz := Prod.ext (R.fixed a.1 _ (factors hz).1) (S.fixed a.2 _ (factors hz).2)
  orbit x hx y hy e := by
    obtain ⟨a,u⟩ := R.orbit _ (factors hx).1 _ (factors hy).1 (congrArg Prod.fst e)
    obtain ⟨b,v⟩ := S.orbit _ (factors hx).2 _ (factors hy).2 (congrArg Prod.snd e)
    exact ⟨(a,b),congrArg (WithLp.toLp 2) (Prod.ext u v)⟩

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

