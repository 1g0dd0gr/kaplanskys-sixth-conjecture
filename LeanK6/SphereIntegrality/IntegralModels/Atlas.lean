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
public import LeanK6.SphereIntegrality.IntegralModels.Passage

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
open Metric
variable {Γ : Type*} [Group Γ] [MulAction Γ X] {A : Motion Γ X M}
    {c : X → V → X} {S : X → Set V}

def Route (F : ∀ i : ℕ, Germ (E i) (-↑i)) (j : V → X) (B : Set V)
    (x y : X) (u : ℕ → M) : Prop :=
  ∃ (P : ℝ → V) (D : ℝ≥0), MapsTo P (Icc 0 1) B ∧ LipschitzOnWith D P (Icc 0 1) ∧
    j (P 0) = x ∧ j (P 1) = y ∧ Passage F (j ∘ P) u

variable {x y z : X}

theorem Route.compare (a : Zone F j B) (p : Route F j B x y u) (q : Route F j B x y v) :
    Close E x y u v := by
  obtain ⟨_,_,mp,hp,px,py,p⟩ := p
  obtain ⟨_,_,mq,hq,qx,qy,q⟩ := q
  exact a.compare mp mq hp hq px qx py qy p q

omit [NormedSpace ℝ V] in
theorem Route.bound (p : Route F j B x y u) : Uniform E x y u := by
  obtain ⟨_,_,_,_,px,py,p⟩ := p
  rw [← px,← py]
  exact p.bound

theorem Route.mul (a : Zone F j B) (p : Route F j B x y u) (q : Route F j B y z v) :
    Route F j B x z (u*v) := by
  obtain ⟨P,_,mp,hp,px,py,p⟩ := p
  obtain ⟨Q,_,mq,hq,qy,qz,q⟩ := q
  have e : P 1 = Q 0 := a.inj (mp (right_mem_Icc.mpr zero_le_one))
    (mq (left_mem_Icc.mpr zero_le_one)) (py.trans qy.symm)
  exact ⟨_,_,broken_mem mp mq,broken_lipschitz hp hq e,by rw [broken_start,px],
    by rw [broken_end,qz],p.join q e⟩

structure Atlas (F : ∀ i : ℕ, Germ (E i) (-↑i)) (c : X → V → X)
    (S : X → Set V) (A : Motion Γ X M) : Prop where
  zone : ∀ x, Zone F (c x) (S x)
  zero : ∀ x, (0 : V) ∈ S x
  center : ∀ x, c x 0 = x
  nb : ∀ x, ∀ U ∈ 𝓝 (0 : V), c x '' (S x ∩ U) ∈ 𝓝 x
  transition : ∀ x y (g : Γ), g • y ∈ c x '' S x →
    ∃ (φ : V → V) (N : Set V) (D : ℝ≥0), N ∈ 𝓝 (0:V) ∧ LipschitzOnWith D φ N ∧
      MapsTo φ N (S x) ∧ ∀ t ∈ N, c x (φ t) = g • c y t
  symm : ∀ g i, (F i).Symmetry (g • ·) (fun x => A.val g x i)

def Chosen (F : ∀ i : ℕ, Germ (E i) (-↑i)) (c : X → V → X)
    (S : X → Set V) (T : X → X → ℕ → M) : Prop :=
  ∀ x w, w ∈ S x → Passage F (c x ∘ (lineMap 0 w : ℝ → V)) (T x (c x w))

theorem Atlas.select (a : Atlas F c S A) : ∃ T, Chosen F c S T := by
  have ex (x y : X) : ∃ u, ∀ w ∈ S x, y = c x w →
      Passage F (c x ∘ (lineMap 0 w : ℝ → V)) u := by
    by_cases m : y ∈ c x '' S x
    · obtain ⟨w,hw,rfl⟩ := m
      obtain ⟨u,hu⟩ := (a.zone x).chord (a.zero x) hw
      refine ⟨u,fun t ht e => ?_⟩
      rw [← (a.zone x).inj hw ht e]
      exact hu
    · exact ⟨1,fun w hw e => (m ⟨w,hw,e.symm⟩).elim⟩
  choose T ht using ex
  exact ⟨T,fun x w hw => ht x _ w hw rfl⟩

theorem Atlas.image (a : Atlas F c S A) (x : X) : c x '' S x ∈ 𝓝 x := by
  simpa using a.nb x Set.univ univ_mem

variable {T : X → X → ℕ → M}

theorem Atlas.inside (a : Atlas F c S A) (h : Chosen F c S T) (m : y ∈ c x '' S x) :
    Route F (c x) (S x) x y (T x y) := by
  obtain ⟨w,hw,rfl⟩ := m
  obtain ⟨_,z⟩ := (a.zone x).data
  refine ⟨lineMap 0 w,_,(z 0).convex.mapsTo_lineMap (a.zero _) hw,
    (lipschitzWith_lineMap _ _).lipschitzOnWith,?_,?_,h _ _ hw⟩
  · rw [lineMap_apply_zero,a.center]
  · rw [lineMap_apply_one]

theorem Atlas.move (a : Atlas F c S A) (h : Chosen F c S T)
    (g : Γ) (m : g • y ∈ c x '' S x) :
    ∀ᶠ z in 𝓝 y, Route F (c x) (S x) (g • y) (g • z) (fun i => A.val g y i * T y z i * (A.val g z i)⁻¹) := by
  obtain ⟨φ,N,D,n,lip,mp,e⟩ := a.transition x y g m
  obtain ⟨r,hr,rn⟩ := Metric.mem_nhds_iff.mp n
  filter_upwards [a.nb y _ (ball_mem_nhds _ hr)] with z hz
  obtain ⟨w,⟨hw,bw⟩,rfl⟩ := hz
  let P := (lineMap (0:V) w : ℝ → V)
  have l : LipschitzOnWith (nnDist (0:V) w) P (Icc 0 1) :=
    (lipschitzWith_lineMap _ _).lipschitzOnWith
  have wn : MapsTo P (Icc 0 1) N :=
    ((convex_ball _ _).mapsTo_lineMap (mem_ball_self hr) bw).mono Subset.rfl rn
  obtain ⟨_,s⟩ := (a.zone y).data
  have cP := (s 0).cont.comp l.continuousOn ((s 0).convex.mapsTo_lineMap (a.zero y) hw)
  refine ⟨φ ∘ P,_,mp.comp wn,lip.comp l wn,?_,?_,?_⟩
  · rw [Function.comp_apply,e _ (wn (left_mem_Icc.mpr zero_le_one))]
    simp [P,a.center]
  · rw [Function.comp_apply,e _ (wn (right_mem_Icc.mpr zero_le_one))]
    simp [P]
  · have tr := (h y w hw).translate (T := A.val g) cP (a.symm g)
    simp only [Function.comp_apply,lineMap_apply_zero,lineMap_apply_one,a.center] at tr
    exact tr.congr fun _ ht => e _ (wn ht)

theorem Atlas.law (a : Atlas F c S A) (h : Chosen F c S T) (x : X) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, Close E x z (T x y * T y z) (T x z) := by
  filter_upwards [eventually_eventually_nhds.mpr (a.image x)] with y hy
  have xy := a.inside h hy.self_of_nhds
  filter_upwards [hy,a.move h (1:Γ) (x := x) (y := y) (by rw [one_smul]; exact hy.self_of_nhds)]
    with z hz yz
  simp only [one_smul,A.one,one_mul,inv_one,mul_one] at yz
  exact Route.compare (a.zone x) (Route.mul (a.zone x) xy yz) (a.inside h hz)

theorem Atlas.equiv (a : Atlas F c S A) (h : Chosen F c S T) (g : Γ) (x : X)
    (cont : Continuous (fun y : X => g • y)) :
    ∀ᶠ y in 𝓝 x, Close E (g • x) (g • y) (T (g • x) (g • y))
      (fun i => A.val g x i * T x y i * (A.val g y i)⁻¹) := by
  filter_upwards [(cont.tendsto x) (a.image (g • x)),
    a.move h g (x := g • x) (y := x) (mem_of_mem_nhds (a.image _))] with y hy e
  exact Route.compare (a.zone _) (a.inside h hy) e

end Germ
end SphereIntegrality
end
