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

public import LeanK6.Rigidity.HarmonicForms.OrbitGerms

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4800

namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Metric Set Module
open scoped RealInnerProductSpace ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


namespace Rotations

variable {X W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {c : W → X} {r : ℝ}
    (R : Rotations ℝ c r) [AddCommMonoid V]

def push (f : W → V) (p : X) : V :=
  if e : ∃ x ∈ ball (0 : W) r, c x = p then R.total f e.choose else 0

theorem push_at (f : W → V) {x : W} (hx : x ∈ ball (0 : W) r) : R.push f (c x) = R.total f x := by
  have e : ∃ y ∈ ball (0 : W) r, c y = c x := ⟨x,hx,rfl⟩
  rw [push,dite_eq_left e]
  exact R.total_eq f e.choose_spec.1 hx e.choose_spec.2

theorem push_none (f : W → V) {p : X} (e : ∀ x ∈ ball (0 : W) r, c x ≠ p) : R.push f p = 0 :=
  dite_eq_right fun ⟨x,hx,k⟩ => e x hx k

def sector (a : W) (i : R.G) : Set W := R.chamber a i ∩ ball 0 r

theorem sector_open (a : W) (i : R.G) : IsOpen (R.sector a i) :=
  (R.chamber_open a i).inter isOpen_ball

def select (a : W) (i : R.G) (p : X) : W :=
  if k : ∃ x ∈ R.sector a i, c x = p then k.choose else 0

theorem select_at {a : W} {i : R.G} {p : X} {x : W}
    (hx : x ∈ R.sector a i) (e : c x = p) : R.select a i p = x := by
  have k : ∃ y ∈ R.sector a i, c y = p := ⟨x,hx,e⟩
  rw [select,dite_eq_left k]
  exact R.chamber_inj _ _ k.choose_spec.1 hx (k.choose_spec.2.trans e.symm)

theorem select_exists {a : W} (i : R.G) {x : W} (hx : x ∈ ball (0 : W) r)
    (k : x ∈ R.good a) : ∃ y ∈ R.sector a i, c y = c x := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp k
  exact ⟨R.turn (i⁻¹*g) x,⟨R.chamber_select hg i,(R.mem _).mpr hx⟩,R.fixed _ x hx⟩

theorem push_sum (f : W → V) {a : W} {x : W} (hx : x ∈ ball (0 : W) r) (k : x ∈ R.good a) :
    R.push f (c x) = ∑ i, f (R.select a i (c x)) := by
  obtain ⟨g,hg⟩ := mem_iUnion.mp k
  rw [R.push_at _ hx,total]
  symm
  refine Fintype.sum_equiv ((Equiv.inv R.G).trans (Equiv.mulRight g)) _ _ (fun i => congrArg f ?_)
  exact R.select_at ⟨R.chamber_select hg i,(R.mem _).mpr hx⟩ (R.fixed _ x hx)

end Rotations

namespace Rotations
open MeasureTheory

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c d : W → X} {D E : W → ℝ}
    (R : Rotations ℝ c 4) (S : Rotations ℝ d 4) (g : Γ)

def Compatible (c d : W → X) (g : Γ) (D E : W → ℝ) : Prop :=
  ∀ y ∈ ball (0 : W) 4, ∀ x ∈ ball (0 : W) 4, c y = g • d x →
    ∃ (φ : W → W) (U : Set W), IsOpen U ∧ y ∈ U ∧ φ y = x ∧ DifferentiableOn ℝ φ U ∧
      MapsTo φ U (ball 0 4) ∧ (∀ z ∈ U, c z = g • d (φ z)) ∧ D y = |(fderiv ℝ φ y).det| * E x

def patch (a b : W) (i : R.G) (j : S.G) : Set W :=
  {y | y ∈ R.sector a i ∧ ∃ x ∈ S.sector b j, c y = g • d x}

def branch (c : W → X) (b : W) (j : S.G) (y : W) : W := S.select b j (g⁻¹ • c y)

end Rotations

namespace Rotations
open MeasureTheory

variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {c d : W → X} {D E : W → ℝ}
    (R : Rotations ℝ c 4) (S : Rotations ℝ d 4) (g : Γ)

variable {a b : W} {i : R.G} {j : S.G}

theorem branch_at {x y : W} (hx : x ∈ S.sector b j) (e : c y = g • d x) :
    S.branch g c b j y = x :=
  S.select_at hx (by rw [e,inv_smul_smul])

theorem branch_mem {y : W} (hy : y ∈ R.patch S g a b i j) :
    S.branch g c b j y ∈ S.patch R g⁻¹ b a j i := by
  obtain ⟨k,x,hx,e⟩ := hy
  rw [S.branch_at g hx e]
  exact ⟨hx,y,k,by rw [e,inv_smul_smul]⟩

theorem cancel {y : W} (hy : y ∈ R.patch S g a b i j) :
    R.branch g⁻¹ d a i (S.branch g c b j y) = y := by
  obtain ⟨k,x,hx,e⟩ := hy
  rw [S.branch_at g hx e]
  exact R.branch_at g⁻¹ k (by rw [e,inv_smul_smul])

theorem branch_inj (a b : W) (i : R.G) (j : S.G) :
    InjOn (S.branch g c b j) (R.patch S g a b i j) :=
  (show LeftInvOn (R.branch g⁻¹ d a i) (S.branch g c b j) (R.patch S g a b i j) from
    fun _ h => R.cancel S g h).injOn

theorem branch_range (a b : W) (i : R.G) (j : S.G) :
    S.branch g c b j '' R.patch S g a b i j = S.patch R g⁻¹ b a j i := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ => R.branch_mem S g) (fun x hx => ?_)
  refine ⟨R.branch g⁻¹ d a i x,?_,?_⟩
  · simpa only [inv_inv] using S.branch_mem R g⁻¹ hx
  · simpa only [inv_inv] using S.cancel R g⁻¹ hx

variable (k : Compatible c d g D E)
include k

theorem branch_law {y : W} (hy : y ∈ R.patch S g a b i j) :
    R.patch S g a b i j ∈ 𝓝 y ∧
    HasFDerivAt (S.branch g c b j) (fderiv ℝ (S.branch g c b j) y) y ∧
    D y = |(fderiv ℝ (S.branch g c b j) y).det| * E (S.branch g c b j y) := by
  obtain ⟨h,x,hx,e⟩ := hy
  obtain ⟨φ,U,oU,yU,t,hφ,_,eq,law⟩ := k y h.2 x hx.2 e
  have dφ := hφ.differentiableAt (oU.mem_nhds yU)
  have n : ∀ᶠ z in 𝓝 y, z ∈ R.patch S g a b i j ∧ S.branch g c b j z = φ z := by
    have hm : φ y ∈ S.sector b j := t.symm ▸ hx
    filter_upwards [oU.mem_nhds yU,(R.sector_open _ _).mem_nhds h,
      dφ.continuousAt.eventually ((S.sector_open _ _).mem_nhds hm)] with z u v w
    exact ⟨⟨v,φ z,w,eq z u⟩,S.branch_at g w (eq z u)⟩
  have eb : S.branch g c b j =ᶠ[𝓝 y] φ := n.mono fun z hz => hz.2
  refine ⟨n.mono fun z hz => hz.1,?_,?_⟩
  · exact (dφ.congr_of_eventuallyEq eb).hasFDerivAt
  · rw [eb.fderiv_eq,eb.self_of_nhds,t,law]

theorem patch_open (a b : W) (i : R.G) (j : S.G) : IsOpen (R.patch S g a b i j) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (R.branch_law S g k h).1

end Rotations

end LeanK6.PeriodMaps.Harmonic.Elliptic
end

