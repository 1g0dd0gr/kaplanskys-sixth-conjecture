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
public import LeanK6.SphereIntegrality.FamiliesOfForms.SheetCriterion

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

variable [FiniteDimensional ℂ E]

abbrev Probe (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  (E × ℂ) × (FormSpace E × FormSpace E) × (E →L[ℂ] E)

def condition (Z : D.Cylinder p) (x y : E) (r : ℂ) (a b : FormSpace E) (T : E →L[ℂ] E) : Prop :=
  y ≠ x ∧ D.det y ≠ 0 ∧ r ≠ 0 ∧ D.test y a ∧ D.test y b ∧
  D.det y * r = Z.num y a - Z.num y b ∧ r • T = (a-b).smulRight (y-x)

def probes (Z : D.Cylinder p) (x : E) (t : Probe E) :=
  Z.condition x t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2

theorem decided (m : x ∈ ball p Z.δ) (a b : FormSpace E) :
    Decided (Z.probes x) ((x,0),(a,b),0) := by
  let t : Probe E := ((x,0),(a,b),0)
  have u : Hol (fun y : Probe E => y.1.1) t := Hol.fst.comp Hol.fst
  have r : Hol (fun y : Probe E => y.1.2) t := Hol.snd.comp Hol.fst
  have l : Hol (fun y : Probe E => y.2.1.1) t := Hol.fst.comp (Hol.fst.comp Hol.snd)
  have k : Hol (fun y : Probe E => y.2.1.2) t := Hol.snd.comp (Hol.fst.comp Hol.snd)
  have v : Hol (fun y : Probe E => y.2.2) t := Hol.snd.comp Hol.snd
  have g := D.hol_det (base m)
  have d := g.comp_of_eq u rfl
  exact (u.decide_ne (Hol.const x)).and ((d.decide_ne (Hol.const 0)).and
    ((r.decide_ne (Hol.const 0)).and ((test_decided (base m) u l).and
    ((test_decided (base m) u k).and
      (((d.mul r).decide_eq ((hol_num (Z := Z) m u l).sub (hol_num (Z := Z) m u k))).and
        ((r.smul v).decide_eq ((l.sub k).tensor (u.sub (Hol.const x)))))))))

theorem condition_of_pair (Z : D.Cylinder p) (x : E) (n : y ≠ x) (h : y ∈ D.good)
    {u v : A.ι y} {r : ℂ} (e : Z.function y u - Z.function y v = r) (d : r ≠ 0) :
    Z.condition x y r (A.ξ y u) (A.ξ y v)
      (r⁻¹ • (A.ξ y u - A.ξ y v).smulRight (y-x)) := by
  refine ⟨n,h.2,d,(test_iff h _).mpr (A.support_self _ _),(test_iff h _).mpr
    (A.support_self _ _),?_,smul_inv_smul₀ d _⟩
  rw [← e,function,function,mul_sub,eq_num h,eq_num h]

theorem condition_info {s : E} {r : ℂ} {a b : FormSpace E} {T : E →L[ℂ] E}
    (m : s ∈ ball p Z.δ) (h : Z.condition x s r a b T) :
    s ∈ D.good ∧ a ∈ A.support s ∧ b ∈ A.support s ∧ r = Z.H₀ s a-Z.H₀ s b := by
  obtain ⟨_,e,_,t,u,p,_⟩ := h
  have q : s ∈ D.good := ⟨base m,e⟩
  refine ⟨q,(test_iff q _).mp t,(test_iff q _).mp u,mul_left_cancel₀ e ?_⟩
  rw [p,mul_sub,eq_num q,eq_num q]

theorem derivative_condition {Y : ℂ → E} {r : ℂ → ℂ} {a b : ℂ → FormSpace E}
    {T : ℂ → E →L[ℂ] E}
    (k : Hol Y z) (u : Hol a z) (v : Hol b z) (m : Y z ∈ ball p Z.δ)
    (w : ∀ᶠ t in 𝓝 z, Z.condition x (Y t) (r t) (a t) (b t) (T t)) :
    r z • T z (deriv Y z) = deriv r z • (Y z - x) := by
  have l := ((k.cont.eventually (isOpen_ball.eventually_mem m)).and w).mono
    fun _ j => condition_info j.1 j.2
  have s := l.self_of_nhds
  have g := along_deriv m s.1 k u.cont (l.mono fun _ j => j.2.1)
  have f := along_deriv m s.1 k v.cont (l.mono fun _ j => j.2.2.1)
  have d : HasDerivAt r (a z (deriv Y z) - b z (deriv Y z)) z :=
    (g.sub f).congr_of_eventuallyEq (l.mono fun _ j => j.2.2.2)
  rw [d.deriv]
  exact congrArg (fun L : E →L[ℂ] E => L (deriv Y z)) w.self_of_nhds.2.2.2.2.2.2


theorem no_probe (m : x ∈ ball p Z.δ) (a b : FormSpace E) :
    ∀ᶠ t in 𝓝 (((x,0),(a,b),0) : Probe E), ¬ Z.probes x t := by
  let _ := FiniteDimensional.completeSpace ℂ E
  by_contra k
  have f : ∃ᶠ t in 𝓝[≠] (((x,0),(a,b),0) : Probe E), Z.probes x t :=
    freq_ne.mpr ((not_eventually.mp k).mono fun t l =>
      ⟨by rintro rfl; exact (not_not.mp l).1 rfl,not_not.mp l⟩)
  obtain ⟨g,d,j,h⟩ := arc_selection (decided m a b) f
  let Y := fun s => (g s).1.1
  let r := fun s => (g s).1.2
  let u := fun s => (g s).2.1.1
  let v := fun s => (g s).2.1.2
  let T := fun s => (g s).2.2
  have y : Hol Y 0 := Hol.fst.comp (Hol.fst.comp d)
  have e : Hol r 0 := Hol.snd.comp (Hol.fst.comp d)
  have c : Hol u 0 := Hol.fst.comp (Hol.fst.comp (Hol.snd.comp d))
  have l : Hol v 0 := Hol.snd.comp (Hol.fst.comp (Hol.snd.comp d))
  have n : Hol T 0 := Hol.snd.comp (Hol.snd.comp d)
  have q : Y 0 = x := by rw [show Y 0 = (g 0).1.1 from rfl,j]
  have o : ∀ᶠ t in 𝓝[≠] (0:ℂ), Z.condition x (Y t) (r t) (u t) (v t) (T t) :=
    h.mono fun _ z => z.2
  have p : ∀ᶠ s in 𝓝 0, Y s ∈ ball p Z.δ :=
    y.cont.eventually (isOpen_ball.eventually_mem (q.symm ▸ m))
  apply no_small_tensor (y.sub (Hol.const x)) (by simp [q]) e (by simp [r,j]) n.cont
    (by simp [T,j])
  filter_upwards [o,mem_nhdsWithin_of_mem_nhds y.near,mem_nhdsWithin_of_mem_nhds c.near,
    mem_nhdsWithin_of_mem_nhds l.near,mem_nhdsWithin_of_mem_nhds p,
    mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp o).eventually_nhds,
    self_mem_nhdsWithin] with s a b c d h w t
  refine ⟨sub_ne_zero.mpr a.1,a.2.2.1,?_⟩
  have i := derivative_condition b c d h ((w.and (eventually_ne_nhds t)).mono fun _ z => z.1 z.2)
  rw [deriv_sub_const]
  exact i

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
