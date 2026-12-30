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
public import LeanK6.Moduli.RootStacks.Equations.GatherComplex
public import LeanK6.Moduli.Stacks.EtaleCharts.Inverse

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open Algebraic RootAlgebra
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {x : E} {n : ℕ}

structure Immerses (f : E → F) (x : E) : Prop where
  hol : ContDiffAt ℂ ω f x
  inj : Function.Injective (fderiv ℂ f x)

theorem Immerses.read {f : E → F} {g : E → G} (hf : Immerses f x)
    (hg : ContDiffAt ℂ ω g x) (a : G → F) (ha : DifferentiableAt ℂ a (g x))
    (e : ∀ᶠ z in 𝓝 x, f z = a (g z)) : Immerses g x := by
  have eq : f =ᶠ[𝓝 x] a ∘ g := e
  refine ⟨hg,fun v w h => hf.inj ?_⟩
  rw [eq.fderiv_eq,fderiv_comp x ha (hg.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h]

theorem start {S : Affine} {s : S.C} (d : Algebraic.Frame S n s)
    {z : CoordSpace n} (hz : z ∈ d.chart.e.source) :
    Immerses (fun y => (d.chart.e y).val) z := by
  have h : Immerses (id : CoordSpace n → CoordSpace n) z :=
    ⟨contDiffAt_id,by rw [fderiv_id]; exact fun _ _ h => h⟩
  apply h.read _ d.coord (d.regular.differentiable (by simp) _)
  · filter_upwards [d.chart.e.open_source.mem_nhds hz] with y hy
    exact (d.param_left hy).symm
  · apply (d.valid hz).2.2.congr_of_eventuallyEq
    filter_upwards [d.chart.e.open_source.mem_nhds hz] with y hy
    exact d.param_eq hy

theorem eval_hol {S : Affine} {f : E → S.C}
    (h : ContDiffAt ℂ ω (fun z => (f z).val) x) (a : S.Coord) :
    ContDiffAt ℂ ω (fun z => Affine.evaluate (f z) a) x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (PolynomialData.smooth p).contDiffAt.comp x h

theorem component {I : Type} [Finite I] (B : I → Affine) (f : E → (Gather.space B).C)
    (h : Immerses (fun z => (f z).val) x) :
    ∃ (i : I) (g : E → (B i).C), (∀ᶠ z in 𝓝 x, (Gather.inc B i).app (g z) = f z) ∧
      Immerses (fun z => (g z).val) x := by
  obtain ⟨i,y,e⟩ := Gather.factor_domain B (f x)
  let p := (Gather.inc B i).map
  let : Nonempty (B i).C := ⟨y⟩
  let g := Function.invFun p ∘ f
  have u : ContinuousAt f x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h.hol.continuousAt
  have op : IsOpen (Set.range p) := (Gather.inc_open B i).isOpen_range
  have eq : ∀ᶠ z in 𝓝 x, (Gather.inc B i).app (g z) = f z := by
    filter_upwards [u (op.mem_nhds (show f x ∈ Set.range p from ⟨y,e⟩))] with z hz
    exact Function.invFun_eq hz
  have d : ContDiffAt ℂ ω (fun z => (g z).val) x := by
    have a : ContDiffAt ℂ ω (fun z => Gather.extract B i (f z)) x :=
      contDiffAt_pi.mpr fun _ => eval_hol h.hol _
    apply a.congr_of_eventuallyEq
    filter_upwards [eq] with z hz
    rw [← hz, Gather.extract_inc]
  exact ⟨i,g,eq,h.read d (Gather.inc B i).ambient
    ((Gather.inc B i).contDiff.differentiable (by simp) _) (eq.mono fun _ t => congrArg Subtype.val t.symm)⟩

theorem principal {I : Type} [Fintype I] (p : MvPolynomial I ℂ)
    {f : E → (Principal.space p).C} (h : Immerses (fun z => (f z).val) x) :
    Immerses (fun z => Principal.read p (f z)) x := by
  let a : (I → ℂ) → Option I → ℂ := fun u i => i.elim (PolynomialData.value p u)⁻¹ u
  apply h.read _ a
  · apply differentiableAt_pi.mpr
    intro i
    cases i with
    | none =>
      exact ((PolynomialData.smooth p (d:=ω)).differentiable (by simp) _).inv (Principal.eval_nonzero p _)
    | some i => exact (differentiable_apply i) _
  · refine Eventually.of_forall fun z => funext fun i => ?_
    cases i with
    | none => exact Principal.inverse_eq p _
    | some i => rfl
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mp h.hol (some i)

end LeanK6.Divisibility.RootMetric
end
