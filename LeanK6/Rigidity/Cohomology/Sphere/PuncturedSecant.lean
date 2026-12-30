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

public import LeanK6.Rigidity.Cohomology.Sphere.SlidingSecant
public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedJet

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

open Topology Filter

namespace Punctured

variable {m : ℕ} {x : Ordered (m+1)} {a : Path x x} {F : I → Ambient}
  (h : Track x a F)

def vector (h : Track x a F) (i : Fin m) (q : I × ℂ) : ℂ :=
  if q.2 = 0 then needle (a q.1) i
  else (((normalized a.continuous h).move q.1 (point x i + q.2) - point (a q.1) i) / q.2) *
    needle x i

theorem vector_ne (i : Fin m) (q : I × ℂ) : vector h i q ≠ 0 := by
  rw [vector]
  split
  · exact needle_ne _ _
  rename_i hd
  apply mul_ne_zero _ (needle_ne _ _)
  refine div_ne_zero (sub_ne_zero.mpr ?_) hd
  rw [← normalized_mark a.continuous h]
  apply Function.Injective.ne ((normalized _ h).bijective _).1
  exact fun e => hd (add_left_cancel (e.trans (add_zero _).symm))

theorem vector_continuous (i : Fin m) : Continuous (vector h i) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,d⟩
  by_cases hd : d = 0
  · subst d
    let f (q : I × ℂ) := needle (a q.1) i / (1 + bend x (a q.1) i * q.2)
    have c : Continuous fun q : I × ℂ => 1 + bend x (a q.1) i * q.2 :=
      continuous_const.add ((((bend_cont x i).comp a.continuous).comp continuous_fst).mul
        continuous_snd)
    have fc : ContinuousAt f (s,0) :=
      (((needle_cont i).comp a.continuous).comp continuous_fst).continuousAt.div
        c.continuousAt (by simp)
    apply fc.congr_of_eventuallyEq
    filter_upwards [normalized_near a.continuous h i s] with q hq
    rw [vector]
    unfold f
    split
    · rename_i hz
      rw [hz,mul_zero,add_zero,div_one]
    rename_i hz
    rw [hq,add_sub_cancel_left]
    field_simp [needle_ne,hz]
  let f := normalized a.continuous h
  have c : Continuous fun q : I × ℂ => f.move q.1 (point x i + q.2) - point (a q.1) i :=
    (f.continuous.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).sub
      (((point_cont i).comp a.continuous).comp continuous_fst)
  have nc : ContinuousAt (fun q : I × ℂ =>
      (f.move q.1 (point x i + q.2) - point (a q.1) i) / q.2 * needle x i) (s,d) :=
    (c.continuousAt.div continuousAt_snd hd).mul continuousAt_const
  apply nc.congr_of_eventuallyEq
  filter_upwards [(continuousAt_snd (p := (s,d))).eventually_ne hd] with q hq
  exact ite_eq_right hq

def secant (h : Track x a F) (q : I × ℂ) : Ordered m :=
  (⟨point (a q.1),point_injective _⟩,fun i => ⟨vector h i q,vector_ne h _ _⟩)

theorem secant_continuous : Continuous (secant h) :=
  ((continuous_pi fun i => ((point_cont i).comp a.continuous).comp continuous_fst).subtype_mk
    _).prodMk (continuous_pi fun i => (vector_continuous h i).subtype_mk _)

theorem secant_zero (t : I) : secant h (t,0) = puncture m (a t) := by
  refine Prod.ext rfl (funext fun i => Subtype.ext ?_)
  exact ite_eq_left rfl

theorem secant_one (t : I) :
    secant h (t,1) = (normalized a.continuous h).slide (puncture m x) 0 t := by
  refine Prod.ext (Subtype.ext (funext fun i => ?_)) (funext fun i => Subtype.ext ?_)
  · change point (a t) i = (normalized a.continuous h).move t (point x i + 0) - 0
    rw [add_zero,sub_zero,normalized_mark]
  change vector h i (t,1) = ((normalized a.continuous h).move t (point x i + 0 + 1) -
    (normalized a.continuous h).move t (point x i + 0)) * needle x i
  rw [vector,ite_eq_right (show (1 : ℂ) ≠ 0 from one_ne_zero),div_one,add_zero,normalized_mark]

theorem secant_static {t : I} (e : a t = x) (hF : F t = 1) (d : ℂ) :
    secant h (t,d) = puncture m x := by
  refine Prod.ext (Subtype.ext (funext fun i => congrArg (fun p => point p i) e))
    (funext fun i => Subtype.ext ?_)
  change vector h i (t,d) = needle x i
  simp only [vector,normalized_id a.continuous h e hF,e]
  split
  · rfl
  rename_i hd
  rw [add_sub_cancel_left,div_self hd,one_mul]

include h in
theorem secant_null (h₀ : F 0 = 1) (h₁ : F 1 = 1) :
    (a.map (puncture m).continuous).Homotopic (Path.refl _) := by
  let f := normalized a.continuous h
  refine Path.Homotopic.trans ?_ (f.slide_null (puncture m x)
    (normalized_id a.continuous h a.source h₀) (normalized_id a.continuous h a.target h₁))
  refine ⟨{ toFun := fun q => secant h (q.2,q.1.val)
            continuous_toFun := (secant_continuous h).comp
              (continuous_snd.prodMk (Complex.continuous_ofReal.comp continuous_fst.subtypeVal))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    change secant h (t,↑(0:ℝ)) = puncture m (a t)
    rw [Complex.ofReal_zero,secant_zero]
  · intro t
    change secant h (t,↑(1:ℝ)) = f.slide (puncture m x) 0 t
    rw [Complex.ofReal_one,secant_one]
  intro s t ht
  change secant h (t,↑s.val) = puncture m (a t)
  rcases ht with ht|ht
  · rw [ht,secant_static h a.source h₀,a.source]
  rw [Set.mem_singleton_iff] at ht
  rw [ht,secant_static h a.target h₁,a.target]

end Punctured

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
