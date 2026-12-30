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

public import LeanK6.LinkInvariants.Limits.Chords

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


def Converges (l : Filter I) (F : I → ℝ → E3) (f : ℝ → E3) : Prop :=
  ∀ t, Tendsto (uncurry F) (l ×ˢ 𝓝 t) (𝓝 (f t))

variable {F G : I → ℝ → E3} {f g : ℝ → E3} {N : I → ℕ}

theorem Converges.along (h : Converges l F f) {U : J → I} (u : Tendsto U k l)
    {T : J → ℝ} (a : Tendsto T k (𝓝 t)) :
    Tendsto (fun j => F (U j) (T j)) k (𝓝 (f t)) := (h t).comp (u.prodMk a)

theorem Converges.pull (h : Converges l F f) {U : J → I} (u : Tendsto U k l) :
    Converges k (F ∘ U) f :=
  fun _ => h.along (u.comp tendsto_fst) tendsto_snd

theorem Converges.blend (h : Converges l F f) (p : Converges l G f)
    {R : I → ℝ} (r : ∀ᶠ i in l, R i ∈ Icc (0 : ℝ) 1) :
    Converges l (fun i t => LinkApprox.blend (F i t) (G i t) (R i)) f :=
  fun t => tendsto_blend (h t) (p t) (tendsto_fst.eventually r)

theorem Converges.secants (h : Converges l F f) (hn : Tendsto N l atTop) :
    Converges l (fun i => secant (F i) (N i)) f := by
  intro t
  have n : Tendsto (fun p : I × ℝ => N p.1) (l ×ˢ 𝓝 t) atTop := hn.comp tendsto_fst
  have m : Tendsto (@Prod.snd I ℝ) (l ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  simp only [secant]
  have r := tendsto_blend (h.along tendsto_fst (tendsto_grid_cell n m))
    (h.along tendsto_fst (tendsto_grid_succ_cell n m))
    (u := fun p => Int.fract ((N p.1 : ℝ) * p.2)) (Eventually.of_forall fun _ =>
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
  unfold LinkApprox.cell at r
  exact r

structure Approaches (l : Filter I) (F G : I → C → ℝ → E3) (f g : C → ℝ → E3)
    (L : C → ℝ → Test) : Prop where
  pos : ∀ c, Converges l (fun i => F i c) (f c)
  field : ∀ c, Converges l (fun i => G i c) (g c)
  chart : ∀ c t, Chart (L c t) l (fun i => F i c) t (g c t)

namespace Approaches
variable {F G F' G' : I → C → ℝ → E3} {f g : C → ℝ → E3} {L : C → ℝ → Test}

theorem pull (h : Approaches l F G f g L) {U : J → I} (u : Tendsto U k l) :
    Approaches k (F ∘ U) (G ∘ U) f g L :=
  ⟨fun c => (h.pos c).pull u, fun c => (h.field c).pull u, fun c t => (h.chart c t).pull u⟩

theorem blend (h : Approaches l F G f g L) (p : Approaches l F' G' f g L)
    {R : I → ℝ} (r : ∀ᶠ i in l, R i ∈ Icc (0 : ℝ) 1) :
    Approaches l (fun i c t => LinkApprox.blend (F i c t) (F' i c t) (R i))
      (fun i c t => LinkApprox.blend (G i c t) (G' i c t) (R i)) f g L :=
  ⟨fun c => (h.pos c).blend (p.pos c) r,fun c => (h.field c).blend (p.field c) r,
    fun c t => (h.chart c t).blend (p.chart c t) r⟩

theorem secants (h : Approaches l F G f g L) (hn : Tendsto N l atTop) :
    Approaches l (fun i c => secant (F i c) (N i))
      (fun i c => secant (G i c) (N i)) f g L :=
  ⟨fun c => (h.pos c).secants hn,fun c => (h.field c).secants hn,
    fun c t => (h.chart c t).secants hn⟩

end Approaches

theorem compact_uniform [TopologicalSpace J] {K : Set J} (h : IsCompact K)
    {P : I → J → Prop} (p : ∀ t ∈ K, ∀ᶠ y : I × J in l ×ˢ 𝓝 t, P y.1 y.2) :
    ∀ᶠ i in l, ∀ t ∈ K, P i t := by
  simp only [← eventually_iSup, ← h.prod_nhdsSet_eq_biSup] at p
  exact p.curry.mono fun _ q => q.self_of_nhdsSet

end LeanK6.Divisibility.LinkLimit
end

