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

public import LeanK6.Rigidity.TangentDirections.PlaneCarry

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
open ColoredDisk ColoredDisk.FramedLifts Endpoint Set
open scoped Classical unitInterval ContDiff

namespace FramedMotion
open Topology Filter

namespace PlaneFlow

open Real

variable {m : ℕ} {x : Ordered m} {f g k : ℂ → ℂ}

def Connect (x : Ordered m) (f g : ℂ → ℂ) : Prop :=
  ∃ A : ℝ → ℂ → ℂ, SmoothPlane A ∧ (∀ t, Frames x x (A t)) ∧ A 0 = f ∧ A 1 = g

namespace Connect

theorem refl (hf : PlaneRegular f) (h : Frames x x f)
    (R : ℝ) (hr : 0 < R) (e : ∀ z, R ≤ ‖z‖ → f z = z) : Connect x f f :=
  ⟨fun _ => f,⟨hf.smooth.comp contDiff_snd,fun _ => hf,R,hr,fun _ => e⟩,fun _ => h,rfl,rfl⟩

theorem trans (h : Connect x f g) (l : Connect x g k) : Connect x f k := by
  obtain ⟨F,hF,u,a,b⟩ := h
  obtain ⟨G,hG,v,c,d⟩ := l
  let p (t : ℝ) := smoothTransition (3*t)
  let q (t : ℝ) := smoothTransition (3*t-2)
  let A t z := F (p t) z + G (q t) z - g z
  have e (t) (ht : t ≤ 1/2) : A t = F (p t) := by
    have hq : q t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    funext z
    simp [A,hq,c]
  have e' (t) (ht : 1/2 ≤ t) : A t = G (q t) := by
    have hp : p t = 1 := smoothTransition.one_of_one_le (by linarith)
    funext z
    simp [A,hp,b]
  have s : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have sp : ContDiff ℝ ∞ p := s.comp (contDiff_const.mul contDiff_id)
  have sq : ContDiff ℝ ∞ q := s.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have sg : ContDiff ℝ ∞ g := b ▸ (hF.regular 1).smooth
  have st (t) : PlaneRegular (A t) ∧ Frames x x (A t) := by
    rcases le_total t (1/2) with ht|ht
    · rw [e _ ht]; exact ⟨hF.regular _,u _⟩
    rw [e' _ ht]; exact ⟨hG.regular _,v _⟩
  obtain ⟨R,hr,dF⟩ := hF.support
  obtain ⟨S,_,dG⟩ := hG.support
  refine ⟨A,⟨((hF.smooth.comp ((sp.comp contDiff_fst).prodMk contDiff_snd)).add
    (hG.smooth.comp ((sq.comp contDiff_fst).prodMk contDiff_snd))).sub
    (sg.comp contDiff_snd),fun t => (st t).1,max R S,lt_max_of_lt_left hr,?_⟩,
    fun t => (st t).2,?_,?_⟩
  · intro t z hz
    rcases le_total t (1/2) with ht|ht
    · rw [e _ ht,dF _ _ (max_le_iff.mp hz).1]
    rw [e' _ ht,dG _ _ (max_le_iff.mp hz).2]
  · rw [e _ (by norm_num),show p 0 = 0 by simp [p],a]
  rw [e' _ (by norm_num),show q 1 = 1 by norm_num [q],d]

end Connect

def mix (r : ℝ) (f g : ℂ → ℂ) (z : ℂ) := f z + r • (g z - f z)

theorem mix_differential (r : ℝ) {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : fderiv ℝ (mix r f g) z =
      fderiv ℝ f z + r • (fderiv ℝ g z - fderiv ℝ f z) :=
  (hf.hasFDerivAt.add ((hg.hasFDerivAt.sub hf.hasFDerivAt).const_smul r)).fderiv

theorem mix_connect (hf : PlaneRegular f) (hg : PlaneRegular g)
    (h : Frames x x f) (k : Frames x x g) {R : ℝ} (hr : 0 < R)
    (e : ∀ z, R ≤ ‖z‖ → f z = z) (d : ∀ z, R ≤ ‖z‖ → g z = z)
    (inj : ∀ r : I, ∀ z, Function.Injective (fderiv ℝ (mix r f g) z)) :
    Connect x f g := by
  let F (t : ℝ) := mix (smoothTransition t) f g
  have s : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have c : ContDiff ℝ ∞ (fun q : ℝ × ℂ => F q.1 q.2) :=
    (hf.smooth.comp contDiff_snd).add ((s.comp contDiff_fst).smul
      ((hg.smooth.comp contDiff_snd).sub (hf.smooth.comp contDiff_snd)))
  have r (t) : smoothTransition t ∈ Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  refine ⟨F,⟨c,fun t => ⟨c.comp (contDiff_const.prodMk contDiff_id),inj ⟨_,r t⟩⟩,
    R,hr,fun t z hz => ?_⟩,fun t => ⟨fun i => ?_,fun i => ?_⟩,?_,?_⟩
  · simp [F,mix,e z hz,d z hz]
  · simp [F,mix,h.points,k.points]
  · rw [show F t = _ from rfl,mix_differential _ (hf.differentiable _) (hg.differentiable _)]
    change fderiv ℝ f _ _ + smoothTransition t • (fderiv ℝ g _ _ - fderiv ℝ f _ _) = _
    rw [h.vectors,k.vectors,sub_self,smul_zero,add_zero]
  · funext z; simp [F,mix]
  funext z; simp [F,mix]

end PlaneFlow

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
