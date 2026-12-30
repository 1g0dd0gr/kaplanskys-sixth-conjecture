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

public import LeanK6.Moduli.MarkedSpheres.Distances

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {x : Stable m r} {a b i j : Fin m}

omit [NeZero r] in
theorem rate_product (ne : i ≠ a) (v : x.val a i b ≠ OnePoint.infty)
    (u : x.val i j a ≠ OnePoint.infty) :
    rootRate x a b i j = value (x.val i j a) * value (x.val a i b) := by
  have h : Tendsto (fun r : Roots m r => r.w i j / r.w a b) (stalk x)
      (𝓝 (value (x.val i j a) * value (x.val a i b))) := by
    refine ((ratio_limit u).mul (ratio_limit v)).congr fun w => ?_
    rw [w.symm a i,div_mul_div_cancel₀ (w.ne _ _ ne)]
  exact h.limUnder_eq

omit [NeZero r] in
theorem continuous_rate (ne : i ≠ a) (v : x.val a i b ≠ OnePoint.infty)
    (u : x.val i j a ≠ OnePoint.infty) :
    ContinuousAt (fun t => rootRate t a b i j) x := by
  have f (l k s : Fin m) (h : x.val l k s ≠ OnePoint.infty) :
      ContinuousAt (fun t : Stable m r => value (t.val l k s)) x :=
    (value_continuousAt h).comp (f:=fun t : Stable m r => t.val l k s)
      (coord_continuous l k s).continuousAt
  apply ((f _ _ _ u).mul (f _ _ _ v)).congr
  filter_upwards [(isOpen_ne_fun (coord_continuous a i b) continuous_const).mem_nhds v,
    (isOpen_ne_fun (coord_continuous i j a) continuous_const).mem_nhds u] with t ht hu
  exact (rate_product ne ht hu).symm

omit [NeZero r] in
theorem rate_flip (x : Stable m r) (a b i j : Fin m) :
    rootRate x a b i j = rootRate x b a i j := by
  unfold rootRate
  exact congrArg (limUnder _) (funext fun w => by rw [w.symm a b])

theorem rotate_finite (g : Gauge m r) (v : x.val a i b ≠ OnePoint.infty) :
    (rotate g x).val a i b ≠ OnePoint.infty := by
  rw [← project_finite,project_rotate,project_finite]
  exact v

theorem rotate_rate (g : Gauge m r) (ne : i ≠ a) (v : x.val a i b ≠ OnePoint.infty)
    (u : x.val i j a ≠ OnePoint.infty) :
    rootRate (rotate g x) a b i j =
      (g.val i j).val.val / (g.val a b).val.val * rootRate x a b i j := by
  rw [rate_product ne (rotate_finite g v) (rotate_finite g u),rate_product ne v u]
  simp only [rotate,move,value_scale _ v,value_scale _ u,Units.val_div_eq_div_val]
  rw [mul_mul_mul_comm,g.property a i,div_mul_div_cancel₀ (g.val i a).val.ne_zero]

namespace Distance
variable {A B : Distance m}

theorem Inside.reduction (h : A.Inside B (forget x)) :
    (A.a ≠ B.a ∧ x.val B.a A.a B.b ≠ OnePoint.infty ∧ x.val A.a A.b B.a ≠ OnePoint.infty) ∨
    (A.a ≠ B.b ∧ x.val B.b A.a B.a ≠ OnePoint.infty ∧ x.val A.a A.b B.b ≠ OnePoint.infty) := by
  have e := (reconstruct_coord x).symm
  have f := B.fork x
  have hi := h (A.fork x).left
  have hj := h (A.fork x).right
  rcases ne_or_eq ((reconstruct x).point (B.locus (forget x)) A.a) ((reconstruct x).point (B.locus (forget x)) B.a)
    with ne|eq
  · have g : (reconstruct x).Fork (B.locus (forget x)) A.a B.a := ⟨f.vertex,hi,f.left,ne⟩
    exact Or.inl ⟨g.ne,finite_at e f hi,finite_at e g hj⟩
  have g : (reconstruct x).Fork (B.locus (forget x)) A.a B.b :=
    ⟨f.vertex,hi,f.right,eq ▸ f.split⟩
  exact Or.inr ⟨g.ne,finite_at e f.symm hi,finite_at e g hj⟩

end Distance

end LeanK6.Divisibility.Moduli
end
