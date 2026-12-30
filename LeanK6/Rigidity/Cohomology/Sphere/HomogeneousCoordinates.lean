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

public import LeanK6.Rigidity.Cohomology.Sphere.SphericalAction
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

abbrev Vec := ℂ × ℂ
def wedge (v w : Vec) : ℂ := v.1*w.2 - v.2*w.1
def Fractional.linear (M : Fractional) (v : Vec) : Vec :=
  (M.a*v.1 + M.b*v.2,M.c*v.1 + M.d*v.2)
def Fractional.identity : Fractional := ⟨1,0,0,1⟩
def Fractional.matrixComp (M N : Fractional) : Fractional :=
  ⟨M.a*N.a+M.b*N.c,M.a*N.b+M.b*N.d,
    M.c*N.a+M.d*N.c,M.c*N.b+M.d*N.d⟩
def Fractional.matrixInv (M : Fractional) : Fractional :=
  ⟨M.d/M.det, -M.b/M.det, -M.c/M.det, M.a/M.det⟩
def Fractional.shift (c : ℂ) : Fractional := ⟨0,-1,1,c⟩

theorem Fractional.det_comp (M N : Fractional) :
    (M.matrixComp N).det = M.det * N.det := by
  unfold matrixComp det
  ring

theorem Fractional.det_inv (M : Fractional) (h : M.det ≠ 0) :
    M.matrixInv.det = M.det⁻¹ := by
  unfold matrixInv
  change M.d/M.det * (M.a/M.det) - (-M.b/M.det) * (-M.c/M.det) = _
  field_simp [h]
  unfold det
  ring

theorem Fractional.linear_comp (M N : Fractional) (v : Vec) :
    (M.matrixComp N).linear v = M.linear (N.linear v) := by
  apply Prod.ext <;> simp only [matrixComp,linear] <;> ring

theorem Fractional.linear_identity (v : Vec) : Fractional.identity.linear v = v := by
  apply Prod.ext <;> simp [identity,linear]

theorem Fractional.linear_inv (M : Fractional) (h : M.det ≠ 0) (v : Vec) :
    M.matrixInv.linear (M.linear v) = v := by
  apply Prod.ext <;> simp only [linear,matrixInv] <;> field_simp [h] <;> unfold det <;> ring

theorem Fractional.inv_linear (M : Fractional) (h : M.det ≠ 0) (v : Vec) :
    M.linear (M.matrixInv.linear v) = v := by
  apply Prod.ext <;> simp only [linear,matrixInv] <;> field_simp [h] <;> unfold det <;> ring

theorem Fractional.linear_wedge (M : Fractional) (v w : Vec) :
    wedge (M.linear v) (M.linear w) = M.det * wedge v w := by
  unfold linear wedge det
  ring

theorem Fractional.linear_smul (M : Fractional) (t : ℂ) (v : Vec) :
    M.linear (t • v) = t • M.linear v := by
  apply Prod.ext <;> change _ = _ <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,linear] <;> ring

theorem Fractional.linear_injective (M : Fractional) (h : M.det ≠ 0) :
    Function.Injective M.linear :=
  Function.LeftInverse.injective (show Function.LeftInverse M.matrixInv.linear M.linear from M.linear_inv h)

theorem Fractional.linear_cont (M : Fractional) : Continuous M.linear := by
  unfold linear
  fun_prop

abbrev HomPoints (m : ℕ) :=
  {v : Fin m → Vec // (∀ i, v i ≠ 0) ∧ ∀ i j, i ≠ j → wedge (v i) (v j) ≠ 0}
abbrev HomFrames (m : ℕ) := HomPoints m × Frames m
def V {m : ℕ} (v : HomFrames m) (i : Fin m) : Vec := v.1.val i
def density {m : ℕ} (v : HomFrames m) (i : Fin m) : ℂ := (v.2 i).val

theorem vec_ne {m : ℕ} (v : HomFrames m) (i : Fin m) : V v i ≠ 0 := v.1.property.1 i
theorem wedge_ne {m : ℕ} (v : HomFrames m) {i j : Fin m} (h : i ≠ j) :
    wedge (V v i) (V v j) ≠ 0 := v.1.property.2 i j h
theorem density_ne {m : ℕ} (v : HomFrames m) (i : Fin m) : density v i ≠ 0 := (v.2 i).property

theorem V_cont {m : ℕ} (i : Fin m) : Continuous fun v : HomFrames m => V v i :=
  (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)

theorem density_cont {m : ℕ} (i : Fin m) : Continuous fun v : HomFrames m => density v i :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

def HomAct {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) : HomFrames m :=
  (⟨fun i => M.linear (V v i), (fun i e => vec_ne v i
      (M.linear_injective h (e.trans (show M.linear 0 = 0 from by simp [Fractional.linear]).symm))),
      fun i j e => by rw [M.linear_wedge]; exact mul_ne_zero h (wedge_ne v e)⟩,
   fun i => ⟨M.det*density v i,mul_ne_zero h (density_ne v i)⟩)

theorem V_act {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) (i : Fin m) :
    V (HomAct M h v) i = M.linear (V v i) := rfl

theorem density_act {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) (i : Fin m) :
    density (HomAct M h v) i = M.det * density v i := rfl

theorem HomAct_cont {m : ℕ} (M : Fractional) (h : M.det ≠ 0) :
    Continuous (HomAct (m:=m) M h) :=
  ((continuous_pi fun i => M.linear_cont.comp (V_cont i)).subtype_mk _).prodMk
    (continuous_pi fun i => (continuous_const.mul (density_cont i)).subtype_mk _)

theorem HomAct_inverse {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) :
    HomAct M.matrixInv (by rw [M.det_inv h]; exact inv_ne_zero h) (HomAct M h v) = v := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact M.linear_inv h (V v i)
  · funext i
    apply Subtype.ext
    change M.matrixInv.det * (M.det * density v i) = density v i
    rw [M.det_inv h,←mul_assoc,inv_mul_cancel₀ h,one_mul]

theorem HomAct_leftInverse {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) :
    HomAct M h (HomAct M.matrixInv (by rw [M.det_inv h]; exact inv_ne_zero h) v) = v := by
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact M.inv_linear h (V v i)
  · funext i
    apply Subtype.ext
    change M.det * (M.matrixInv.det * density v i) = density v i
    rw [M.det_inv h,←mul_assoc,mul_inv_cancel₀ h,one_mul]

def HomHomeo {m : ℕ} (M : Fractional) (h : M.det ≠ 0) : HomFrames m ≃ₜ HomFrames m where
  toFun := HomAct M h
  invFun := HomAct M.matrixInv (by rw [M.det_inv h]; exact inv_ne_zero h)
  left_inv := HomAct_inverse M h
  right_inv := HomAct_leftInverse M h
  continuous_toFun := HomAct_cont M h
  continuous_invFun := HomAct_cont _ _

abbrev HomOpen (m : ℕ) := {v : HomFrames m // ∀ i, (V v i).2 ≠ 0}

def dehom {m : ℕ} (v : HomOpen m) : Ordered m × Frames m := by
  refine ((⟨fun i => (V v.val i).1 / (V v.val i).2,?_⟩,
    fun i => ⟨-density v.val i / (V v.val i).2^2,
      div_ne_zero (neg_ne_zero.mpr (density_ne v.val i)) (pow_ne_zero _ (v.property i))⟩),
    fun i => ⟨(V v.val i).2,v.property i⟩)
  intro i j h
  by_contra e
  have q := (div_eq_div_iff (v.property i) (v.property j)).mp h
  exact wedge_ne v.val e (sub_eq_zero.mpr (q.trans (mul_comm _ _)))

theorem dehom_cont {m : ℕ} : Continuous (dehom (m:=m)) := by
  have c (i : Fin m) : Continuous fun v : HomOpen m => V v.val i :=
    (V_cont i).comp continuous_subtypeVal
  unfold dehom
  apply Continuous.prodMk
  · apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_pi fun i => (continuous_fst.comp (c i)).div₀
        (continuous_snd.comp (c i)) (fun v => v.property i)
    · apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      exact (((density_cont i).comp continuous_subtypeVal).neg.div₀
        ((continuous_snd.comp (c i)).pow 2) (fun v => pow_ne_zero _ (v.property i)))
  · apply continuous_pi
    intro i
    exact (continuous_snd.comp (c i)).subtype_mk _

def homify {m : ℕ} (w : Ordered m × Frames m) : HomOpen m := by
  let v (i : Fin m) : Vec := (w.1.1.val i * (w.2 i).val,(w.2 i).val)
  refine ⟨(⟨v,?_,?_⟩,fun i => ⟨-(w.1.2 i).val * (w.2 i).val^2,?_⟩),fun i => (w.2 i).property⟩
  · intro i e
    exact (w.2 i).property (congrArg Prod.snd e)
  · intro i j h
    have ee : wedge (v i) (v j) = (w.1.1.val i - w.1.1.val j) * (w.2 i).val * (w.2 j).val := by
      unfold wedge v
      ring
    rw [ee]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (mark_ne w.1.1 h)) (w.2 i).property) (w.2 j).property
  · exact mul_ne_zero (neg_ne_zero.mpr (w.1.2 i).property) (pow_ne_zero _ (w.2 i).property)

theorem homify_dehom {m : ℕ} (v : HomOpen m) : homify (dehom v) = v := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply Prod.ext
    · change ((V v.val i).1/(V v.val i).2) * (V v.val i).2 = _
      rw [div_mul_cancel₀ _ (v.property i)]
      rfl
    · rfl
  · funext i
    apply Subtype.ext
    change -(-density v.val i / (V v.val i).2^2) * (V v.val i).2^2 = density v.val i
    rw [neg_div,neg_neg,div_mul_cancel₀ _ (pow_ne_zero _ (v.property i))]

theorem dehom_homify {m : ℕ} (w : Ordered m × Frames m) : dehom (homify w) = w := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      change (w.1.1.val i * (w.2 i).val) / (w.2 i).val = _
      rw [mul_div_cancel_right₀ _ (w.2 i).property]
    · funext i
      apply Subtype.ext
      change -(-(w.1.2 i).val * (w.2 i).val ^ 2) / (w.2 i).val ^ 2 = _
      rw [neg_mul,neg_neg,mul_div_cancel_right₀ _ (pow_ne_zero _ (w.2 i).property)]
  · rfl

theorem homify_cont {m : ℕ} : Continuous (homify (m:=m)) := by
  have u (i : Fin m) : Continuous fun w : Ordered m × Frames m => w.1.1.val i :=
    (continuous_apply i).comp (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))
  have a (i : Fin m) : Continuous fun w : Ordered m × Frames m => (w.1.2 i).val :=
    continuous_subtypeVal.comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have b (i : Fin m) : Continuous fun w : Ordered m × Frames m => (w.2 i).val :=
    continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
  exact (((continuous_pi fun i => ((u i).mul (b i)).prodMk (b i)).subtype_mk _).prodMk
    (continuous_pi fun i => ((a i).neg.mul ((b i).pow 2)).subtype_mk _)).subtype_mk _

def homChart (m : ℕ) : HomOpen m ≃ₜ (Ordered m × Frames m) where
  toFun := dehom
  invFun := homify
  left_inv := homify_dehom
  right_inv := dehom_homify
  continuous_toFun := dehom_cont
  continuous_invFun := homify_cont

abbrev HomDomain {m : ℕ} (M : Fractional) :=
  {v : HomFrames m // ∀ i, (M.linear (V v i)).2 ≠ 0}

def readHomeo {m : ℕ} (M : Fractional) (h : M.det ≠ 0) :
    HomDomain (m:=m) M ≃ₜ (Ordered m × Frames m) :=
  ((HomHomeo M h).subtype (fun _ => Iff.rfl)).trans (homChart m)

def read {m : ℕ} (M : Fractional) (h : M.det ≠ 0) (v : HomDomain (m:=m) M) : Ordered m :=
  (readHomeo M h v).1

theorem read_cont {m : ℕ} (M : Fractional) (h : M.det ≠ 0) : Continuous (read (m:=m) M h) :=
  continuous_fst.comp (readHomeo M h).continuous

theorem read_open {m : ℕ} (M : Fractional) (h : M.det ≠ 0) : IsOpenMap (read (m:=m) M h) :=
  isOpenMap_fst.comp (readHomeo M h).isOpenMap


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
