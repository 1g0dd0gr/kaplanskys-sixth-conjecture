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

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A periodic complex path can be approximated uniformly by periodic
paths avoiding zero. Two real polynomial approximations suffice. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open scoped unitInterval
open Polynomial
set_option maxHeartbeats 850000

theorem real_loop_polynomial (f : C(I,ℝ)) (h : f 0 = f 1) {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ[X], p.eval 0 = p.eval 1 ∧ ∀ t : I, |p.eval t.val - f t| < 3*ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε he
  have ht (t : I) : |p.eval t.val - f t| < ε :=
    (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn _ - f) t).trans_lt hp
  have h0 : |p.eval 0 - f 0| < ε := ht 0
  have h1 : |p.eval 1 - f 1| < ε := ht 1
  let a := p.eval 1 - p.eval 0
  have ha : |a| < 2*ε := by
    calc
      |a| = |(p.eval 1 - f 1) + - (p.eval 0 - f 0)| := by rw [←h]; congr 1; unfold a; ring
      _ ≤ |p.eval 1 - f 1| + |p.eval 0 - f 0| := by simpa only [abs_neg] using! abs_add_le (p.eval 1 - f 1) (-(p.eval 0 - f 0))
      _ < _ := by linarith
  refine ⟨p - C a * X, ?_, fun t => ?_⟩
  · simp [a]
  · rw [eval_sub,eval_mul,eval_C,eval_X]
    calc
      |p.eval t.val - a*t.val - f t| ≤ |p.eval t.val - f t| + |a*t.val| := by
        rw [sub_right_comm (p.eval t.val)]
        exact abs_sub _ _
      _ ≤ |p.eval t.val - f t| + |a| := by
        have h := t.property.2
        rw [abs_mul,abs_of_nonneg t.property.1]
        exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) h)
      _ < 3*ε := by linarith [ht t]

theorem complex_loop_zero_free (f : C(I,ℂ)) (h : f 0 = f 1) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(I,ℂ), g 0 = g 1 ∧ (∀t:I, g t ≠ 0) ∧ ∀t:I, ‖g t - f t‖ < ε := by
  classical
  let η := ε / 10
  have hn : 0 < η := by positivity
  let r : C(I,ℝ) := ⟨fun t => (f t).re, Complex.continuous_re.comp f.continuous⟩
  let s : C(I,ℝ) := ⟨fun t => (f t).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨p,hp,ap⟩ := real_loop_polynomial r (congrArg Complex.re h) hn
  obtain ⟨q,hq,aq⟩ := real_loop_polynomial s (congrArg Complex.im h) hn
  have wide : -η < η := by linarith
  have choose_small (bad : Set ℝ) (fin : bad.Finite) :
      ∃ v ∈ Set.Ioo (-η) η, v ∉ bad := by
    by_contra! n
    exact (Set.Ioo_infinite wide) (fin.subset n)
  obtain ⟨b,hb,nb⟩ := choose_small {-q.eval 0} (Set.finite_singleton _)
  let Q := q + C b
  have Qn : Q ≠ 0 := by
    intro e
    have e' := congrArg (eval (0:ℝ)) e
    apply nb
    simp only [Q,eval_add,eval_C,eval_zero,Set.mem_singleton_iff] at e' ⊢
    linarith
  let bad := Q.roots.toFinset.image (fun t => -p.eval t)
  obtain ⟨a,ha,na⟩ := choose_small (bad : Set ℝ) bad.finite_toSet
  let g : C(I,ℂ) := ⟨fun t => Complex.ofReal (p.eval t.val + a) + Complex.ofReal (Q.eval t.val) * Complex.I, by
    have p' : Continuous (fun t : I => p.eval t.val) := p.continuous.comp continuous_subtype_val
    have q' : Continuous (fun t : I => Q.eval t.val) := Q.continuous.comp continuous_subtype_val
    fun_prop⟩
  have gre (t : I) : (g t).re = p.eval t.val + a := by simp [g,Complex.add_re,Complex.mul_re]
  have gim (t : I) : (g t).im = q.eval t.val + b := by simp [g,Q,Complex.add_im,Complex.mul_im]
  refine ⟨g, Complex.ext (by rw [gre,gre]; exact congrArg (·+a) hp)
    (by rw [gim,gim]; exact congrArg (·+b) hq), ?_, ?_⟩
  · intro t z
    have re := congrArg Complex.re z
    have im := congrArg Complex.im z
    rw [gre,Complex.zero_re] at re
    rw [gim,Complex.zero_im] at im
    have qz : Q.eval t.val = 0 := by simpa [Q] using! im
    exact na (Finset.mem_image.mpr ⟨t.val,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots Qn).mpr qz),by linarith⟩)
  · intro t
    have A : |a| < η := abs_lt.mpr ha
    have B : |b| < η := abs_lt.mpr hb
    have rp : |p.eval t.val + a - (f t).re| ≤ |p.eval t.val - (f t).re| + |a| := by
      rw [add_sub_right_comm]
      exact abs_add_le _ _
    have rq : |q.eval t.val + b - (f t).im| ≤ |q.eval t.val - (f t).im| + |b| := by
      rw [add_sub_right_comm]
      exact abs_add_le _ _
    have rap : |p.eval t.val - (f t).re| < 3*η := ap t
    have raq : |q.eval t.val - (f t).im| < 3*η := aq t
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    rw [Complex.sub_re,Complex.sub_im,gre,gim]
    dsimp [η] at *
    linarith

end LeanK6.PeriodMaps.Sphere.Geo.Special
end


/-! Free loop deformations, with explicit conversion to endpoint-fixed
homotopies in a topological group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open scoped unitInterval
set_option maxHeartbeats 850000

abbrev Cycle (X : Type*) [TopologicalSpace X] := {f : C(I,X) // f 0 = f 1}

namespace Cycle
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Flow (p q : Cycle X) :=
  ContinuousMap.HomotopyWith p.val q.val (fun f => f 0 = f 1)

def const (x : X) : Cycle X := ⟨ContinuousMap.const I x,rfl⟩

def map (φ : C(X,Y)) (p : Cycle X) : Cycle Y := ⟨φ.comp p.val,congrArg φ p.property⟩

def combine (φ : C(X × Y,Z)) (p : Cycle X) (q : Cycle Y) : Cycle Z :=
  ⟨φ.comp (p.val.prodMk q.val),by
    change φ (p.val 0,q.val 0) = φ (p.val 1,q.val 1)
    rw [p.property,q.property]⟩

theorem Flow.even {p q : Cycle X} (F : Flow p q) (s : I) :
    F (s,0) = F (s,1) := F.prop' s

def Flow.map (φ : C(X,Y)) {p q : Cycle X} (F : Flow p q) : Flow (map φ p) (map φ q) where
  toContinuousMap := φ.comp F.toContinuousMap
  map_zero_left t := congrArg φ (F.apply_zero t)
  map_one_left t := congrArg φ (F.apply_one t)
  prop' s := congrArg φ (F.even s)

def Flow.combine (φ : C(X × Y,Z)) {p p' : Cycle X} {q q' : Cycle Y}
    (F : Flow p p') (G : Flow q q') : Flow (combine φ p q) (combine φ p' q') where
  toContinuousMap := φ.comp (F.toContinuousMap.prodMk G.toContinuousMap)
  map_zero_left t := congrArg φ (Prod.ext (F.apply_zero t) (G.apply_zero t))
  map_one_left t := congrArg φ (Prod.ext (F.apply_one t) (G.apply_one t))
  prop' s := congrArg φ (Prod.ext (F.even s) (G.even s))

def Flow.refl (p : Cycle X) : Flow p p :=
  ContinuousMap.HomotopyWith.refl p.val p.property

def Flow.cast {p q p' q' : Cycle X} (F : Flow p q) (hp : p=p') (hq : q=q') :
    Flow p' q' := hp ▸ hq ▸ F

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def fromPath {x : G} (p : Path x x) : Cycle G :=
  ⟨p.toContinuousMap,p.source.trans p.target.symm⟩

def Flow.based {x : G} (p : Path x x) (F : Flow (fromPath p) (const 1)) :
    Path.Homotopy p (Path.refl x) where
  toFun z := F z * (F (z.1,0))⁻¹ * x
  continuous_toFun := (F.continuous.mul (F.continuous.comp
    (continuous_fst.prodMk continuous_const)).inv).mul continuous_const
  map_zero_left t := by rw [F.apply_zero,F.apply_zero]; change p t * (p 0)⁻¹ * x = p t
                        rw [p.source,mul_assoc,inv_mul_cancel,mul_one]
  map_one_left t := by rw [F.apply_one,F.apply_one]; simp [const]
  prop' s t ht := by
    rcases ht with (rfl | rfl)
    · simp
    · change F (s,1) * (F (s,0))⁻¹ * x = p 1
      rw [←F.even,p.target,mul_inv_cancel,one_mul]

def Flow.walk {x : G} (F : Flow (const x) (const 1)) : Path x 1 where
  toFun t := F (t,0)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := F.apply_zero _
  target' := F.apply_one _

open CategoryTheory

theorem simply_connected_of_cycles (h : ∀ f : Cycle G, Nonempty (Flow f (const 1))) :
    SimplyConnectedSpace G := by
  apply simply_connected_iff_paths_homotopic.mpr
  let p (x : G) := (h (const x)).some.walk
  refine ⟨⟨⟨1⟩,fun x y => ⟨(p x).trans (p y).symm⟩⟩,fun x y => ⟨?_⟩⟩
  intro a b
  let f : FundamentalGroupoid G := ⟨x⟩
  let g : FundamentalGroupoid G := ⟨y⟩
  change (a : f ⟶ g) = b
  have id (w : f ⟶ f) : w = 𝟙 f := by
    refine Quotient.inductionOn w ?_
    intro v
    exact Quotient.sound ⟨((h (fromPath v)).some).based v⟩
  have e : (a : f ⟶ g) ≫ CategoryTheory.inv (b : f ⟶ g) =
      (b : f ⟶ g) ≫ CategoryTheory.inv (b : f ⟶ g) :=
    (id _).trans (id _).symm
  exact (cancel_mono _).mp e

end Group
end Cycle
end LeanK6.PeriodMaps.Sphere.Geo.Special
end
