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

public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

namespace Punctured

variable {m : ℕ}

def bracket (v : HomFrames (m+1)) (i j : Fin (m+1)) : ℂ :=
  wedge (V v i) (V v j)

theorem bracket_cont (i j : Fin (m+1)) : Continuous (fun v => bracket v i j) := by
  unfold bracket wedge
  have h := V_cont i
  have k := V_cont j
  exact (h.fst.mul k.snd).sub (h.snd.mul k.fst)

theorem bracket_ne (v : HomFrames (m+1)) (i : Fin m) : bracket v i.succ 0 ≠ 0 :=
  wedge_ne v (Fin.succ_ne_zero i)

theorem bracket_change {v w : HomFrames (m+1)} {M : Fractional} {s : Fin (m+1) → ℂˣ}
    (h : ∀ i, V w i = (s i).val • M.linear (V v i)) (i j : Fin (m+1)) :
    bracket w i j = (s i).val * (s j).val * M.det * bracket v i j := by
  rw [bracket,bracket,h,h,mul_assoc,← Fractional.linear_wedge]
  simp only [wedge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def offsetValue (j i : Fin m) (v : HomFrames (m+1)) : ℂ :=
  density v 0 * bracket v i.succ j.succ / (bracket v i.succ 0 * bracket v j.succ 0)

def tangentValue (i : Fin m) (v : HomFrames (m+1)) : ℂ :=
  -density v 0 * density v i.succ / (bracket v i.succ 0)^2

def offset (j i : Fin m) : C(Homogeneous (m+1),ℂ) := by
  refine ⟨Quotient.lift (offsetValue j i) ?_,?_⟩
  · intro v w h
    obtain ⟨M,hM,s,hv,hd⟩ := h
    simp only [offsetValue,hd,bracket_change hv]
    field_simp [hM,(s _).ne_zero,bracket_ne]
  · apply (@isQuotientMap_quotient_mk' _ _ (homogeneousSetoid (m+1))).continuous_iff.mpr
    exact ((density_cont _).mul (bracket_cont _ _)).div
      ((bracket_cont _ _).mul (bracket_cont _ _))
      (fun v => mul_ne_zero (bracket_ne _ _) (bracket_ne _ _))

def direction (i : Fin m) : C(Homogeneous (m+1),ℂ) := by
  refine ⟨Quotient.lift (tangentValue i) ?_,?_⟩
  · intro v w h
    obtain ⟨M,hM,s,hv,hd⟩ := h
    simp only [tangentValue,hd,bracket_change hv]
    field_simp [hM,(s _).ne_zero,bracket_ne]
  · apply (@isQuotientMap_quotient_mk' _ _ (homogeneousSetoid (m+1))).continuous_iff.mpr
    exact ((density_cont _).neg.mul (density_cont _)).div
      ((bracket_cont _ _).pow 2) (fun v => pow_ne_zero _ (bracket_ne _ _))

theorem bracket_affine (x : Ordered (m+1)) (i j : Fin (m+1)) :
    bracket (ofAffine x) i j = center x i - center x j := by
  simp [bracket,V_ofAffine,wedge,center]

theorem offset_affine (j i : Fin m) (x : Ordered (m+1)) :
    offset j i (affine (m+1) x) = point x i - point x j := by
  change offsetValue j i (ofAffine x) = _
  simp only [offsetValue,bracket_affine,density_ofAffine]
  change -tangent x 0 * (center x i.succ - center x j.succ) /
    (displacement x i * displacement x j) = _
  rw [point,point]
  field_simp [displacement_ne]
  unfold displacement
  ring

theorem direction_affine (i : Fin m) (x : Ordered (m+1)) :
    direction i (affine (m+1) x) = needle x i := by
  change tangentValue i (ofAffine x) = _
  simp only [tangentValue,bracket_affine,density_ofAffine,neg_neg,mul_neg,neg_mul,needle]
  rfl

theorem offset_inj (h : 3 ≤ m+1) (j : Fin m) (v : Homogeneous (m+1)) (z : ℂ) :
    Function.Injective fun i => offset j i v + z := by
  obtain ⟨x,rfl⟩ := affine_surjective h v
  intro i k e
  simp only [offset_affine,add_left_inj,sub_left_inj] at e
  exact point_injective x e

theorem direction_ne (h : 3 ≤ m+1) (i : Fin m) (v : Homogeneous (m+1)) :
    direction i v ≠ 0 := by
  obtain ⟨x,rfl⟩ := affine_surjective h v
  rw [direction_affine]
  exact needle_ne _ _

def anchored (h : 3 ≤ m+1) (j : Fin m) : C(Homogeneous (m+1) × ℂ,Ordered m) where
  toFun v := (⟨fun i => offset j i v.1 + v.2,offset_inj h j v.1 v.2⟩,
    fun i => ⟨direction i v.1,direction_ne h i v.1⟩)
  continuous_toFun :=
    ((continuous_pi fun i => ((offset j i).continuous.comp continuous_fst).add
      continuous_snd).subtype_mk _).prodMk
      (continuous_pi fun i => ((direction i).continuous.comp continuous_fst).subtype_mk _)

theorem anchored_affine (h : 3 ≤ m+1) (j : Fin m) (x : Ordered (m+1)) :
    anchored h j (affine (m+1) x,point x j) = puncture m x := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => Subtype.ext
    (direction_affine i x))
  change offset j i (affine (m+1) x) + point x j = point x i
  rw [offset_affine,sub_add_cancel]

theorem puncture_null (h : 3 ≤ m+1) {x : Ordered (m+1)} (a : Path x x)
    (H : (a.map (affine (m+1)).continuous).Homotopic (Path.refl _)) :
    (a.map (puncture m).continuous).Homotopic (Path.refl _) := by
  let j : Fin m := ⟨0,by omega⟩
  obtain ⟨F⟩ := H
  let k (q : I × I) := point (a q.2) j + (q.1.val : ℂ) * (point x j - point (a q.2) j)
  have hk : Continuous k := by unfold k; fun_prop
  refine ⟨{ toFun := fun q => anchored h j (F q,k q)
            continuous_toFun := (anchored h j).continuous.comp (F.continuous.prodMk hk)
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    simp only [F.apply_zero,k,show (0:I).val = 0 from rfl,Complex.ofReal_zero,zero_mul,add_zero]
    exact anchored_affine h j (a t)
  · intro t
    simp only [F.apply_one,k,show (1:I).val = 1 from rfl,Complex.ofReal_one,one_mul,add_sub_cancel]
    exact anchored_affine h j x
  intro s t ht
  have he : F (s,t) = affine (m+1) (a t) := F.prop s t ht
  change anchored h j (F (s,t),k (s,t)) = puncture m (a t)
  rw [he]
  have ht' : a t = x := by
    rcases ht with ht | ht
    · rw [ht,a.source]
    · rw [Set.mem_singleton_iff] at ht
      rw [ht,a.target]
  simp only [k,ht',sub_self,mul_zero,add_zero,anchored_affine]

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
