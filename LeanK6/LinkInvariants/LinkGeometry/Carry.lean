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

public import LeanK6.LinkInvariants.LinkGeometry.Hold

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

def swivel (d x y v : E3) := v + (⟪d,v⟫ / ⟪d,x⟫) • (y-x)

theorem swivel_independent {d x y v : E3} (a : 0 < ⟪d,x⟫) (b : 0 < ⟪d,y⟫)
    (g : LinearIndependent ℝ ![x,v]) : LinearIndependent ℝ ![y,swivel d x y v] := by
  have z : y ≠ 0 := fun e => b.ne' (by rw [e,inner_zero_right])
  have m (q : ℝ) (u : swivel d x y v = q • y) : False := by
    have e := congrArg (fun w : E3 => ⟪d,w⟫) u
    simp only [swivel,inner_add_right,real_inner_smul_right,inner_sub_right] at e
    have r : ⟪d,v⟫ / ⟪d,x⟫ = q := by
      apply mul_right_cancel₀ b.ne'
      linarith only [e,div_mul_cancel₀ ⟪d,v⟫ a.ne']
    rw [swivel,r] at u
    have p : v = q • x := by rw [← add_sub_cancel_right v (q • (y-x)),u];module
    by_cases w : q = 0
    · exact g.ne_zero 1 (by simpa [w] using p)
    exact (linearIndependent_fin2.mp g).2 q⁻¹ (show q⁻¹ • v = x by rw [p,inv_smul_smul₀ w])
  apply linearIndependent_fin2.mpr
  refine ⟨fun e => m 0 (e.trans (zero_smul _ _).symm),fun q e => ?_⟩
  change q • swivel d x y v = y at e
  by_cases w : q = 0
  · exact z (by rw [← e,w,zero_smul])
  exact m q⁻¹ ((inv_smul_smul₀ w _).symm.trans (congrArg (q⁻¹ • ·) e))

def Acute (L M : C1Link C E3) : Prop :=
  ∀ c t, 0 < ⟪deriv (L.curve c) t,deriv (M.curve c) t⟫

variable [TopologicalSpace I] {N : I → C1Link C E3}

theorem Vary.pull [TopologicalSpace J] (h : Vary N) {P : J → I} (p : Continuous P) :
    Vary (fun j => N (P j)) :=
  ⟨fun c => (h.point c).comp ((p.comp continuous_fst).prodMk continuous_snd),
    fun c => (h.tangent c).comp ((p.comp continuous_fst).prodMk continuous_snd)⟩

theorem Vary.rotates (h : Vary N) (e : ∀ j, Acute L (N j)) (i : I)
    (F : LinkApprox.Framing (N i)) : Flexible N (fun j c t =>
      swivel (deriv (L.curve c) t) (deriv ((N i).curve c) t) (deriv ((N j).curve c) t)
        (F.vector c t)) := by
  refine ⟨h,fun c => ?_,fun j c t => ?_,fun j c t =>
    swivel_independent (e i c t) (e j c t) (F.transverse c t)⟩
  · have d := (constant_vary (I:=I) L).tangent c
    have v := (constant_vary (I:=I) (N i)).tangent c
    have f := (F.smooth c).continuous.comp (continuous_snd (X:=I))
    exact f.add ((((d.inner f).div (d.inner v) fun y => (e i c y.2).ne').smul
      ((h.tangent c).sub v)))
  simp only [periodic_derivative (L.periodic c) t,periodic_derivative ((N i).periodic c) t,
    periodic_derivative ((N j).periodic c) t,F.periodic c t]

variable [Finite C]

theorem Vary.acute (h : Vary N) (i : I) : ∀ᶠ j in 𝓝 i, Acute (N i) (N j) := by
  have u : ∀ᶠ j in 𝓝 i, ∀ c, ∀ t ∈ Icc (0:ℝ) 1,
      0 < ⟪deriv ((N i).curve c) t,deriv ((N j).curve c) t⟫ := by
    refine eventually_all.mpr fun c => ?_
    apply compact_uniform isCompact_Icc
    intro t _
    rw [← nhds_prod_eq]
    exact (((constant_vary (I:=I) (N i)).tangent c).inner (h.tangent c)).continuousAt.eventually
      (Ioi_mem_nhds (real_inner_self_pos.mpr ((N i).immersed c t)))
  filter_upwards [u] with j r c t
  have a := r c (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rwa [periodic_fract (periodic_derivative ((N i).periodic c)),
    periodic_fract (periodic_derivative ((N j).periodic c))] at a

theorem Vary.carry (h : Vary N) {i j : I}
    (u : JoinedIn {x | Acute L (N x)} i j) (S : Stereo) (col : C → D) :
    kind S (N i) col ⊆ kind S (N j) col := by
  suffices e : kind S (N (u.somePath 0)) col ⊆ kind S (N (u.somePath 1)) col by
    rwa [Path.source,Path.target] at e
  rintro _ ⟨F,rfl⟩
  have a := h.pull u.somePath.continuous
  have b := a.rotates (L:=L) u.somePath_mem 0 F
  exact b.holds F (by intro c;funext t;simp [swivel]) S col

theorem Vary.kind_eq [LocallyPathConnectedSpace I] [PreconnectedSpace I]
    (h : Vary N) (S : Stereo) (col : C → D) (i j : I) :
    kind S (N i) col = kind S (N j) col := by
  apply isPreconnected_univ.induction₂
    (fun i j => kind S (N i) col = kind S (N j) col)
    _ (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ u => u.symm) (mem_univ i) (mem_univ j)
  intro x _
  have u : ∀ᶠ y in 𝓝 x, JoinedIn {j | Acute (N x) (N j)} x y := pathComponentIn_mem_nhds (h.acute x)
  filter_upwards [u.filter_mono nhdsWithin_le_nhds] with y m
  exact Subset.antisymm (h.carry m S col) (h.carry m.symm S col)

end LeanK6.Divisibility.Geometry
end

