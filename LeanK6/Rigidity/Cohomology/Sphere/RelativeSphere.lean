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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereTracks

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

def chain {T : Type*} (F G : I → T) (t : I) : T :=
  if h : t.val ≤ 1/2 then F ⟨2*t.val,by constructor <;> linarith [t.property.1]⟩
  else G ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩

theorem chain_zero {T : Type*} (F G : I → T) : chain F G 0 = F 0 := by
  rw [chain,dite_eq_left (show (0:I).val ≤ 1/2 from by change (0 : ℝ) ≤ 1/2; norm_num)]
  exact congrArg F (Subtype.ext (show 2*(0:ℝ) = 0 by ring))

theorem chain_one {T : Type*} (F G : I → T) : chain F G 1 = G 1 := by
  rw [chain,dite_eq_right (show ¬ (1:I).val ≤ 1/2 from by change ¬ (1 : ℝ) ≤ 1/2; norm_num)]
  exact congrArg G (Subtype.ext (show 2*(1:ℝ)-1 = 1 by ring))

theorem continuous_chain {F G : I → Ambient} (e : F 1 = G 0)
    (hf : Continuous fun q : I × TwoSphere => F q.1 q.2)
    (hg : Continuous fun q : I × TwoSphere => G q.1 q.2) :
    Continuous fun q : I × TwoSphere => chain F G q.1 q.2 := by
  let a : C(I × TwoSphere,TwoSphere) := ⟨_,hf⟩
  let b : C(I × TwoSphere,TwoSphere) := ⟨_,hg⟩
  let p : Path (a.curry 0) (a.curry 1) := ⟨a.curry,rfl,rfl⟩
  let r : Path (a.curry 1) (b.curry 1) :=
    ⟨b.curry,ContinuousMap.ext (fun z => congrArg (fun f : Ambient => f z) e.symm),rfl⟩
  apply (((p.trans r).continuous.comp continuous_fst).eval continuous_snd).congr
  intro q
  simp only [Function.comp_apply,Path.trans_apply,chain]
  split <;> rfl

variable {m : ℕ} {x y z w : Ordered m} {f g h : Ambient}

theorem Track.chain_track {F G : I → Ambient} {a : Path y z} {b : Path z w}
    (ha : Track x a F) (hb : Track x b G) (e : F 1 = G 0) :
    Track x (a.trans b) (chain F G) := by
  refine ⟨continuous_chain e ha.continuous hb.continuous,?_⟩
  intro i t
  obtain ⟨r,hr,h₁⟩ := ha.uniform i
  obtain ⟨s,hs,h₂⟩ := hb.uniform i
  filter_upwards [continuousAt_snd.tendsto
    (Metric.closedBall_mem_nhds _ (lt_min hr hs))] with q hq
  change q.2 ∈ Metric.closedBall _ _ at hq
  rw [Metric.mem_closedBall,dist_eq_norm,le_min_iff] at hq
  rw [chain,Path.trans_apply]
  split
  · exact h₁ _ _ hq.1
  · exact h₂ _ _ hq.2

def Relative (x y : Ordered m) (f g : Ambient) : Prop :=
  ∃ F : I → Ambient, F 0 = f ∧ F 1 = g ∧ Track x (fun _ => y) F

namespace Relative

theorem refl (hf : AffineAt x y f) : Relative x y f f :=
  ⟨fun _ => f,rfl,rfl,Track.of_const hf⟩

theorem symm (H : Relative x y f g) : Relative x y g f := by
  obtain ⟨F,rfl,rfl,h⟩ := H
  exact ⟨F ∘ unitInterval.symm,congrArg F unitInterval.symm_zero,
    congrArg F unitInterval.symm_one,h.pull unitInterval.continuous_symm⟩

theorem trans (A : Relative x y f g) (B : Relative x y g h) : Relative x y f h := by
  obtain ⟨F,rfl,rfl,k⟩ := A
  obtain ⟨G,r,rfl,l⟩ := B
  refine ⟨chain F G,chain_zero _ _,chain_one _ _,continuous_chain r.symm k.continuous l.continuous,?_⟩
  intro i t
  obtain ⟨a,ha,h₁⟩ := k.uniform i
  obtain ⟨b,hb,h₂⟩ := l.uniform i
  filter_upwards [continuousAt_snd.tendsto
    (Metric.closedBall_mem_nhds _ (lt_min ha hb))] with q hq
  change q.2 ∈ Metric.closedBall _ _ at hq
  rw [Metric.mem_closedBall,dist_eq_norm,le_min_iff] at hq
  rw [chain]
  split
  · exact h₁ _ _ hq.1
  · exact h₂ _ _ hq.2

theorem after (H : Relative x y f g) (hk : AffineAt y z h) :
    Relative x z (h*f) (h*g) := by
  obtain ⟨F,rfl,rfl,k⟩ := H
  exact ⟨_,rfl,rfl,k.after hk⟩

theorem before (H : Relative y z f g) (hk : AffineAt x y h) :
    Relative x z (f*h) (g*h) := by
  obtain ⟨F,rfl,rfl,k⟩ := H
  exact ⟨_,rfl,rfl,k.before hk⟩

theorem normalized (hg : AffineAt x y g) :
    Relative x y f g ↔ Relative x x (g⁻¹ * f) 1 := by
  constructor
  · intro h
    simpa only [inv_mul_cancel] using h.after hg.inverse
  intro h
  simpa only [mul_inv_cancel_left,mul_one] using h.after hg

theorem first (H : Relative x y f g) : AffineAt x y f := by
  obtain ⟨F,rfl,_,h⟩ := H
  exact h.at_time 0

theorem last (H : Relative x y f g) : AffineAt x y g := H.symm.first

theorem uniform_sphere (H : Relative x y f g) :
    ∃ F : I → Ambient, F 0 = f ∧ F 1 = g ∧
      (Continuous fun q : I × TwoSphere => F q.1 q.2) ∧
      (Continuous fun q : I × TwoSphere => (F q.1).symm q.2) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ t z, ‖z - center x i‖ ≤ r →
        F t z = (germ x y i z : TwoSphere) := by
  obtain ⟨F,rfl,rfl,h⟩ := H
  exact ⟨F,rfl,rfl,h.continuous,continuous_inverse F h.continuous,h.uniform⟩

end Relative

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
