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
public import LeanK6.LinkInvariants.GeneralPosition.Witness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open Set Filter Topology

def Typical (P : (V → ℝ) → Prop) : Prop :=
  IsOpen {x | P x} ∧ Dense {x | P x}

theorem typical_and {P Q : (V → ℝ) → Prop} (hp : Typical P) (hq : Typical Q) :
    Typical (fun x => P x ∧ Q x) :=
  ⟨hp.1.inter hq.1, hp.2.inter_of_isOpen_left hq.2 hp.1⟩

private theorem typical_approx {P : (V → ℝ) → Prop} [Finite V]
    (hP : Typical P) (x : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : V → ℝ, (∀ i, |z i - x i| < ε) ∧ P z := by
  have op : IsOpen {z : V → ℝ | ∀ i, |z i - x i| < ε} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  exact hP.2.inter_open_nonempty _ op ⟨x,fun i => by simpa using hε⟩

section Analytic
variable [Fintype V]

theorem typical_all {ι : Sort*} [Finite ι] {P : (V → ℝ) → ι → Prop}
    (h : ∀ i, Typical (fun x => P x i)) :
    Typical (fun x => ∀ i, P x i) := by
  unfold Typical
  rw [Set.ofPred_forall]
  exact ⟨isOpen_iInter_of_finite fun i => (h i).1,
    dense_iInter_of_isOpen (fun i => (h i).1) (fun i => (h i).2)⟩

theorem typical_ne {f g : (V → ℝ) → ℝ}
    (hf : ∀ x, AnalyticAt ℝ f x) (hg : ∀ x, AnalyticAt ℝ g x)
    (w : ∃ x, f x ≠ g x) :
    Typical (fun x => f x ≠ g x) := by
  refine ⟨isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt)
    (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt), ?_⟩
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x,hx⟩
  by_contra h
  have eq : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with z hz
    by_contra hz'
    exact h ⟨z,hz,hz'⟩
  have ef : AnalyticOnNhd ℝ f univ := fun z _ => hf z
  have eg : AnalyticOnNhd ℝ g univ := fun z _ => hg z
  obtain ⟨z,hz⟩ := w
  exact hz (ef.eqOn_of_preconnected_of_eventuallyEq eg isPreconnected_univ
    (mem_univ x) eq (mem_univ z))

theorem analytic_coord (i : V) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => u i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) i).analyticAt x

theorem analytic_slope (y : V → ℝ) (a b : V) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => slope u y a b) x := by
  simp only [slope, div_eq_mul_inv]
  exact ((analytic_coord b x).fun_sub (analytic_coord a x)).fun_mul analyticAt_const

theorem analytic_xAt (y : V → ℝ) (a b : V) (t : ℝ) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => xAt u y a b t) x :=
  (analytic_coord a x).fun_add ((analytic_slope y a b x).fun_mul analyticAt_const)

private theorem analytic_delta (p : Pairing V) (y : V → ℝ) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => p.delta u y) x :=
  (analytic_slope y p.a p.b x).fun_sub (analytic_slope y p.c p.d x)

private theorem analytic_gap (p : Pairing V) (y : V → ℝ) (t : ℝ) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => p.gap u y t) x :=
  (analytic_xAt y p.a p.b t x).fun_sub (analytic_xAt y p.c p.d t x)

private theorem analytic_det (p q : Pairing V) (y : V → ℝ) (x : V → ℝ) :
    AnalyticAt ℝ (fun u : V → ℝ => p.det q u y) x :=
  ((analytic_gap p y 0 x).fun_mul (analytic_delta q y x)).fun_sub
    ((analytic_gap q y 0 x).fun_mul (analytic_delta p y x))

private theorem typical_inj :
    Typical (fun x : V → ℝ => ∀ i j, i ≠ j → x i ≠ x j) := by
  apply typical_all
  intro i
  apply typical_all
  intro j
  apply typical_all
  intro hij
  exact typical_ne (analytic_coord i) (analytic_coord j)
    ⟨probe i,by simp [probe,hij.symm]⟩

variable {y : V → ℝ}

private theorem typical_triple (y : V → ℝ) :
    Typical (fun x : V → ℝ => ∀ a b c, a ≠ b → a ≠ c → b ≠ c → xAt x y a b (y c) ≠ x c) := by
  apply typical_all
  intro a
  apply typical_all
  intro b
  apply typical_all
  intro c
  apply typical_all
  intro _
  apply typical_all
  intro hac
  apply typical_all
  intro hbc
  exact typical_ne (analytic_xAt y a b (y c)) (analytic_coord c)
    ⟨probe c,by simp [probe, xAt, slope,hac,hbc]⟩

private theorem typical_delta (hy : Function.Injective y) :
    Typical (fun x : V → ℝ => ∀ p : Pairing V, p.delta x y ≠ 0) := by
  apply typical_all
  intro p
  exact typical_ne (analytic_delta p y) (fun _ => analyticAt_const)
    ⟨probe p.a,p.probe_delta hy p.mates_ab⟩

private theorem typical_vertex (hy : Function.Injective y) :
    Typical (fun x : V → ℝ => ∀ (p : Pairing V) i, p.gap x y (y i) ≠ 0) := by
  apply typical_all
  intro p
  apply typical_all
  intro i
  exact typical_ne (analytic_gap p y (y i)) (fun _ => analyticAt_const)
    (p.gap_witness hy (y i))

private theorem typical_det (hy : Function.Injective y) :
    Typical (fun x : V → ℝ => ∀ p q : Pairing V, ¬p.Same q → p.det q x y ≠ 0) := by
  apply typical_all
  intro p
  apply typical_all
  intro q
  apply typical_all
  intro hn
  exact typical_ne (analytic_det p q y) (fun _ => analyticAt_const)
    (p.det_witness q hy hn)

end Analytic

theorem exists_injective_near [Finite V] (y : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : V → ℝ, (∀ i, |Y i - y i| < ε) ∧ Function.Injective Y := by
  let := Fintype.ofFinite V
  obtain ⟨Y,hY,h⟩ := typical_approx typical_inj y hε
  refine ⟨Y,hY,?_⟩
  intro i j e
  by_contra hn
  exact h i j hn e

theorem exists_regular_fixed_y [Finite V] (x : V → ℝ) {y : V → ℝ}
    (hy : Function.Injective y) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : V → ℝ, (∀ i, |X i - x i| < ε) ∧ Regular X y := by
  let := Fintype.ofFinite V
  obtain ⟨X,hX,triples,deltas,verts,dets⟩ := typical_approx
    (typical_and (typical_triple y) (typical_and (typical_delta hy)
      (typical_and (typical_vertex hy) (typical_det hy)))) x hε
  have hpar (p : Pairing V) : slope X y p.a p.b ≠ slope X y p.c p.d :=
    sub_ne_zero.mp (deltas p)
  refine ⟨X,hX,hy,triples,hpar,?_,?_⟩
  · intro p i he
    apply verts p i
    have eq := p.meet X y (hpar p)
    rw [he] at eq
    exact sub_eq_zero.mpr eq
  · intro p q he
    by_contra hn
    exact dets p q hn (p.det_eq_zero_of_level q X y (deltas p) (deltas q) he)

theorem exists_regular [Finite V] (x y : V → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X Y : V → ℝ, (∀ i, |X i - x i| < ε) ∧ (∀ i, |Y i - y i| < ε) ∧ Regular X Y := by
  obtain ⟨Y,hY,hy⟩ := exists_injective_near y hε
  obtain ⟨X,hX,h⟩ := exists_regular_fixed_y x hy hε
  exact ⟨X,Y,hX,hY,h⟩

end LeanK6.Divisibility.LinkPosition
end

