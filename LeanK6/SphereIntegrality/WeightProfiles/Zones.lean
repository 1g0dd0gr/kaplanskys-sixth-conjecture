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
public import LeanK6.SphereIntegrality.WeightProfiles.Periodic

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
open scoped ContDiff RealInnerProductSpace
open Metric Set HarmonicMaps LeanK6.PeriodMaps.Harmonic Elliptic
attribute [local instance] InnerProductSpace.complexToReal
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {D : ClosedHermitianForm Γ X}
open Module
variable {K W : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ} {ρ : Γ →* End K W} {N : X → Bld K W n}
open Finset
open scoped Classical
namespace Profile
variable {S : Profile D ρ N} {p x : X}
variable {f g : S.Values ℝ} {d e : S.Values (Covec D.E)}
variable {P : ℝ}
namespace Periodic
variable (T : S.Periodic P) {σ : ℝ}

def pool (S : Profile D ρ N) (σ : ℝ) (x : X) (i : S.ι x) :=
  univ.filter fun j => S.gap x j i < σ

omit [IsUltrametricDist K] in
@[simp] theorem mem_pool {i j : S.ι x} : j ∈ pool S σ x i ↔ S.gap x j i < σ := by
  simp [pool]

omit [IsUltrametricDist K] in
theorem pool_ne (a : 0 < σ) (i : S.ι x) : (pool S σ x i).Nonempty :=
  ⟨i,mem_pool.mpr (by simpa)⟩

structure Zone (σ : ℝ) (x : X) : Prop where
  equal : ∀ i j, S.gap x i j < σ → pool S σ x i = pool S σ x j
  short : ∃ a : S.ι x → ℝ, (∀ i, Cong P (a i) (T.t x i)) ∧
    ∀ i j, S.gap x i j < σ → |a i - a j| < P/4
  stable : let _ := D.top
           ∀ᶠ y in 𝓝 x, ∀ i j, S.gap y i j < σ ↔ S.gap x (S.branch x y i) (S.branch x y j) < σ

theorem zone_pull (a : Γ) (h : T.Zone σ (a • x)) : T.Zone σ x := by
  let _ := D.top
  constructor
  · intro i j e
    have l := h.equal (S.perm a x i) (S.perm a x j) (by rwa [S.gap_perm])
    ext k
    simpa only [mem_pool,S.gap_perm] using
      (show S.perm a x k ∈ pool S σ _ (S.perm a x i) ↔ S.perm a x k ∈ pool S σ _ (S.perm a x j)
        by rw [l])
  · obtain ⟨b,k,r⟩ := h.short
    exact ⟨b ∘ S.perm a x,fun i => (k _).trans (T.act a x i),
      fun i j e => r _ _ (by rwa [S.gap_perm])⟩
  · filter_upwards [((D.smul_cont a).tendsto x).eventually h.stable,S.perm_branch a x] with y l k i j
    simpa only [S.gap_perm,k] using l (S.perm a y i) (S.perm a y j)

def shift (σ : ℝ) : S.Values ℝ := fun x i =>
  avg (S.mult x) (pool S σ x i) (fun j => central P (T.t x j - T.t x i))

theorem central_cong {u v : ℝ} (h : Cong P u v) : central P u = central P v := by
  by_cases e : ∃ t, Cong P t u ∧ |t| < P/2
  · obtain ⟨t,k,r⟩ := e
    rw [central_eq k r,central_eq (k.trans h) r]
  have b : ¬∃ t, Cong P t v ∧ |t| < P/2 :=
    fun ⟨t,k,r⟩ => e ⟨t,k.trans h.symm,r⟩
  rw [central,central,dite_eq_right e,dite_eq_right b]

theorem central_perm (a : Γ) (x : X) (i j : S.ι x) :
    central P (T.t (a • x) (S.perm a x i) - T.t (a • x) (S.perm a x j)) =
      central P (T.t x i - T.t x j) :=
  central_cong ((T.act a x i).sub (T.act a x j))

variable [FiniteDimensional K W]

theorem shift_perm [CharZero K] (a : Γ) (x : X) (i : S.ι x) :
    T.shift σ (a • x) (S.perm a x i) = T.shift σ x i := by
  symm
  exact avg.reindex (S.perm a x) (fun j => by simp [S.gap_perm]) (fun j => (S.perm_mass a x j).symm)
    (fun j _ => (T.central_perm a x j i).symm)

theorem shift_eq (s : 0 < σ) {a : S.ι x → ℝ}
    (k : ∀ i, Cong P (a i) (T.t x i)) (r : ∀ i j, S.gap x i j < σ → |a i - a j| < P/2)
    (i : S.ι x) :
    T.shift σ x i = avg (S.mult x) (pool S σ x i) a - a i := by
  rw [← avg.sub_const (S.positive x) (pool_ne s i)]
  exact avg.congr _ fun j e => central_eq ((k j).sub (k i)) (r _ _ (mem_pool.mp e))

theorem shift_sub (s : 0 < σ) (h : T.Zone σ x) {i j : S.ι x} (e : S.gap x i j < σ) :
    T.shift σ x i - T.shift σ x j = -central P (T.t x i - T.t x j) := by
  obtain ⟨a,k,r⟩ := h.short
  have b := T.shift_eq s k (fun i j q => (r _ _ q).trans (by linarith [T.pos]))
  rw [b i,b j,h.equal i j e,central_eq ((k i).sub (k j)) ((r i j e).trans (by linarith [T.pos]))]
  ring

theorem const_jet (S : Profile D ρ N) (x : X) (a : S.ι x → ℝ) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, S.BranchJet (fun z i => a (S.branch x z i)) 0 y := by
  let _ := D.top
  filter_upwards [S.compose x] with y e
  constructor
  · intro i
    apply (Deriv.const D y (a (S.branch x y i))).congr
    filter_upwards [S.bag_nonempty y,e] with z b h
    symm
    exact mean_fixed _ (b i) fun j hj => by simp only [h,Function.comp_apply,hj]
  apply Thin.constant
  filter_upwards [e] with z h i j k
  simp only [h,Function.comp_apply,k]

theorem aligned (h : T.Zone σ x) :
    let _ := D.top
    ∃ f : S.Values ℝ, ∀ᶠ y in 𝓝 x, (∀ i, Cong P (f y i) (T.t y i)) ∧
      S.BranchJet f T.d y ∧ ∀ i j, S.gap y i j < σ → |f y i - f y j| < P/2 := by
  let _ := D.top
  obtain ⟨a,k,r⟩ := h.short
  let b := fun i => a i - T.lift x x i
  let l : S.Values ℝ := fun y i => b (S.branch x y i)
  let f := T.lift x + l
  have d : ∀ᶠ y in 𝓝 x, S.BranchJet f T.d y := by
    filter_upwards [T.rep x,const_jet S x b] with y rep j
    simpa only [add_zero] using rep.2.add j
  refine ⟨f,?_⟩
  filter_upwards [T.rep x,d,h.stable,d.self_of_nhds.cont (show 0 < P/8 by linarith [T.pos])] with
    y rep j w u
  refine ⟨fun i => ?_,j,fun i t e => ?_⟩
  · have c := (k (S.branch x y i)).trans ((T.here x).1 _).symm
    simpa only [f,l,b,Pi.add_apply,sub_self,add_zero] using
      (rep.1 i).add (c.sub (Cong.refl P (T.lift x x (S.branch x y i))))
  · have v (i : S.ι y) : |f y i - a (S.branch x y i)| < P/8 := by
      have eq (k : S.ι x) : f x k = a k := by
        simp [f,l,b]
      simpa only [eq] using u i
    have c := r _ _ ((w i t).mp e)
    have b' := v t
    rw [abs_sub_comm] at b'
    exact (abs_sub_le _ (a (S.branch x y i)) _).trans_lt
      (by linarith only [v i,b',c,abs_sub_le (a (S.branch x y i)) (a (S.branch x y t)) (f y t)])

end Periodic
end Profile

end Tilt
end SphereIntegrality
end
