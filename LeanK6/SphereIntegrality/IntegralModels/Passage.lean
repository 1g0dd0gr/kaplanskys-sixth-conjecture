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
public import LeanK6.SphereIntegrality.IntegralModels.Broken

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Set

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

variable {M X : Type*} [Group M] [TopologicalSpace X]

namespace Germ
open AffineMap
open scoped NNReal
variable {E : ℕ → Estimate X M} {F : ∀ i : ℕ, Germ (E i) (-↑i)}
    {γ : ℝ → X} {u v : ℕ → M}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Set V} {j : V → X} {P Q : ℝ → V} {C : ℝ} {D R : ℝ≥0}

def Uniform (E : ℕ → Estimate X M) (x y : X) (u : ℕ → M) : Prop :=
  ∃ L : ℝ, ∀ i, (E i).bd x y L (u i)

def Close (E : ℕ → Estimate X M) (x y : X) (u v : ℕ → M) : Prop :=
  ∃ L : ℝ, ∀ i, (E i).gap x y (-↑i+L) (u i) (v i)

def Passage (F : ∀ i : ℕ, Germ (E i) (-↑i)) (γ : ℝ → X) (u : ℕ → M) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ i, ∃ f, (F i).Along γ 0 1 L f ∧ f 1 = u i

theorem Passage.bound (h : Passage F γ u) : Uniform E (γ 0) (γ 1) u := by
  obtain ⟨L,_,h⟩ := h
  refine ⟨L,fun i => ?_⟩
  obtain ⟨f,hf,e⟩ := h i
  rw [← e]
  exact hf.bd 1 (right_mem_Icc.mpr zero_le_one)

theorem Passage.congr {δ : ℝ → X} (h : Passage F γ u)
    (e : EqOn δ γ (Icc 0 1)) : Passage F δ u := by
  obtain ⟨L,hl,h⟩ := h
  refine ⟨L,hl,fun i => ?_⟩
  obtain ⟨f,hf,hf'⟩ := h i
  exact ⟨f,hf.congr e,hf'⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem Passage.join (p : Passage F (j ∘ P) u) (q : Passage F (j ∘ Q) v)
    (e : P 1 = Q 0) : Passage F (j ∘ broken P Q) (u*v) := by
  obtain ⟨L,hl,h⟩ := p
  obtain ⟨U,hu,h'⟩ := q
  refine ⟨L+U,add_nonneg hl hu,fun i => ?_⟩
  obtain ⟨f,hf,ef⟩ := h i
  obtain ⟨g,hg,eg⟩ := h' i
  obtain ⟨w,hw,ew⟩ := hf.broken hg e hu
  exact ⟨w,hw,by rw [ew,ef,eg,Pi.mul_apply]⟩

structure Zone (F : ∀ i : ℕ, Germ (E i) (-↑i)) (j : V → X) (B : Set V) : Prop where
  inj : InjOn j B
  data : ∃ C : ℝ, ∀ i, (F i).ChartBound j B C

theorem Zone.pass (h : Zone F j B) (m : MapsTo P (Icc 0 1) B)
    (d : LipschitzOnWith D P (Icc 0 1)) : ∃ u, Passage F (j ∘ P) u := by
  obtain ⟨C,h⟩ := h.data
  choose f hf using fun i => (h i).along m d
  exact ⟨fun i => f i 1,_,mul_nonneg zero_le_two (mul_nonneg (h 0).pos D.coe_nonneg),
    fun i => ⟨f i,hf i,rfl⟩⟩

theorem Zone.chord (h : Zone F j B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ u, Passage F (j ∘ (lineMap x y : ℝ → V)) u := by
  obtain ⟨_,d⟩ := h.data
  exact h.pass ((d 0).convex.mapsTo_lineMap hx hy) (lipschitzWith_lineMap _ _).lipschitzOnWith

theorem Zone.compare (h : Zone F j B)
    (mp : MapsTo P (Icc 0 1) B) (mq : MapsTo Q (Icc 0 1) B)
    (hp : LipschitzOnWith D P (Icc 0 1)) (hq : LipschitzOnWith R Q (Icc 0 1))
    {x y : X} (px : j (P 0) = x) (qx : j (Q 0) = x) (py : j (P 1) = y) (qy : j (Q 1) = y)
    (p : Passage F (j ∘ P) u) (q : Passage F (j ∘ Q) v) : Close E x y u v := by
  obtain ⟨L,_,h₁⟩ := p
  obtain ⟨U,_,h₂⟩ := q
  obtain ⟨C,c⟩ := h.data
  have zero := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have one := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have start := h.inj (mp zero) (mq zero) (px.trans qx.symm)
  have stop := h.inj (mp one) (mq one) (py.trans qy.symm)
  refine ⟨5*max (max L U) (2*(C*↑(D+R)))+5,fun i => ?_⟩
  obtain ⟨f,hf,ef⟩ := h₁ i
  obtain ⟨g,hg,eg⟩ := h₂ i
  rw [← add_assoc,← px,← py,← ef,← eg]
  exact (c i).compare mp mq hp hq start stop hf hg

structure Symmetry {E : Estimate X M} {k : ℝ} (F : Germ E k)
    (s : X → X) (T : X → M) : Prop where
  bd : ∀ {x y a u}, E.bd x y a u → E.bd (s x) (s y) a (T x * u * (T y)⁻¹)
  gap : ∀ {x y a u v}, E.gap x y a u v →
    E.gap (s x) (s y) a (T x * u * (T y)⁻¹) (T x * v * (T y)⁻¹)
  matchF : ∀ x, ∀ᶠ y in 𝓝 x, E.gap (s x) (s y) k (F.F (s x) (s y)) (T x * F.F x y * (T y)⁻¹)

theorem Passage.translate {s : X → X} {T : X → ℕ → M} (h : Passage F γ u)
    (c : ContinuousOn γ (Icc 0 1)) (t : ∀ i, (F i).Symmetry s (fun x => T x i)) :
    Passage F (s ∘ γ) (fun i => T (γ 0) i * u i * (T (γ 1) i)⁻¹) := by
  obtain ⟨L,hl,h⟩ := h
  refine ⟨L,hl,fun i => ?_⟩
  obtain ⟨f,hf,e⟩ := h i
  let r (z : ℝ) := T (γ 0) i * f z * (T (γ z) i)⁻¹
  refine ⟨r,⟨by simp [r,hf.init],fun z hz => (t i).bd (hf.bd z hz),?_⟩,by simp only [r,e]⟩
  intro z hz
  filter_upwards [(c z hz).eventually ((t i).matchF _),hf.near z hz] with w hw hw'
  have g := (E i).left ((t i).bd (hf.bd z hz)) hw
  rw [add_comm L] at g
  apply (E i).trans g
  have eq : T (γ 0) i * f z * (T (γ z) i)⁻¹ *
        (T (γ z) i * (F i).F (γ z) (γ w) * (T (γ w) i)⁻¹) =
      T (γ 0) i * (f z * (F i).F (γ z) (γ w)) * (T (γ w) i)⁻¹ := by group
  rw [eq]
  exact (t i).gap hw'

structure Motion (Γ X M : Type*) [Group Γ] [Group M] where
  val : Γ → X → ℕ → M
  one : ∀ x i, val 1 x i = 1

def stationary {Γ : Type*} [Group Γ] (A : Γ →* M) : Motion Γ X M :=
  ⟨fun g _ _ => A g,fun _ _ => map_one A⟩

end Germ
end SphereIntegrality
end
