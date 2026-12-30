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

public import LeanK6.SphereIntegrality.Arithmetic.Section

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Descent of a geometric representation to a split arithmetic fundamental group.
Continuity of the descended representation follows from a compact quotient.
Multiplicativity is tested on dense discrete Frobenius powers, so a set-theoretic
choice of geometric lifts suffices.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
namespace Split
variable {G Δ V : Type*} [Group G] [Group Δ] [TopologicalSpace G] [TopologicalSpace Δ]
  [CompactSpace G] [T2Space Δ] [IsTopologicalGroup Δ]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
  {A : MulAut G} (S : Split G Δ A)
  (ρ : G →* End ℂ V) (R : Hat →* End ℂ V) (h : S.geo.ker ≤ ρ.ker)
  (c : Lisse σ ρ) (b : Lisse σ R)
  (U : (End ℂ V)ˣ) (e : ∀ g v, U.val (ρ g v) = ρ (A g) (U.val v))
  (r : R.comp (iota Cyclic) = steps U)

include c b h
theorem value_continuous :
    Continuous fun d => matrixAt σ V (S.value ρ R d) := by
  apply S.quotient.continuous_iff.mpr
  have eq : (fun d => matrixAt σ V (S.value ρ R d)) ∘ S.point =
      (fun z => matrixAt σ V (ρ z.1) * matrixAt σ V (R z.2)) := by
    funext z; rw [Function.comp_apply,point,S.value_eq ρ R h,map_mul]
  rw [eq]
  exact (((lisse_iff σ ρ).mp c).comp continuous_fst).mul
    (((lisse_iff σ R).mp b).comp continuous_snd)

include e r

theorem value_mul (a d : Δ) :
    S.value ρ R (a*d) = S.value ρ R a * S.value ρ R d := by
  let F := S.value ρ R
  have cf : Continuous fun d => matrixAt σ V (F d) := S.value_continuous σ ρ R h c b
  have each (x y : G) (w : Hat) (z : Hat) :
      F (S.geo x * S.sec z * (S.geo y * S.sec w)) = ρ x * R z * (ρ y * R w) := by
    let f (z : Hat) := matrixAt σ V (F (S.geo x * S.sec z * (S.geo y * S.sec w)))
    let g (z : Hat) := matrixAt σ V (ρ x * R z * (ρ y * R w))
    have h₁ : Continuous f := cf.comp ((continuous_const.mul S.cs).mul continuous_const)
    have h₂ : Continuous g := by
      simp only [g,map_mul]
      exact (continuous_const.mul ((lisse_iff σ R).mp b)).mul continuous_const
    apply (matrixAt σ V).injective
    refine (dense Cyclic).induction_on z (isClosed_eq h₁ h₂) ?_
    intro n
    dsimp only [f,g,F]
    have rn : R (iota Cyclic n) = (U^n.toAdd).val := DFunLike.congr_fun r n
    have ny : R (iota Cyclic n) * ρ y = ρ ((A^n.toAdd) y) * R (iota Cyclic n) := by
      rw [rn]
      exact LinearMap.ext (normalizer_zpow ρ A U e n.toAdd y)
    rw [mul_assoc,← mul_assoc (S.sec _),S.commute,← mul_assoc,← mul_assoc,← map_mul,
      mul_assoc,← map_mul,S.value_eq ρ R h,map_mul,map_mul]
    rw [mul_assoc (ρ x),← mul_assoc (R _),ny]
    simp only [map_mul,mul_assoc]
  have x := each (S.coord a) (S.coord d) (S.deg d) (S.deg a)
  rw [S.coord_eq,S.coord_eq] at x
  exact x

theorem descent (du : LinearMap.det U.val = 1) :
    ∃ F : Δ →* End ℂ V, Lisse σ F ∧ F.comp S.geo = ρ ∧
      ∀ d, LinearMap.det (F d) = LinearMap.det (ρ (S.coord d)) := by
  let F : Δ →* End ℂ V := {
    toFun := S.value ρ R
    map_one' := by simpa using S.value_eq ρ R h 1 1
    map_mul' := S.value_mul σ ρ R h c b U e r }
  have cf : Lisse σ F := (lisse_iff σ F).mpr (S.value_continuous σ ρ R h c b)
  refine ⟨F,cf,?_,?_⟩
  · apply MonoidHom.ext
    intro g
    change S.value ρ R (S.geo g) = ρ g
    simpa using S.value_eq ρ R h g 1
  intro d
  change LinearMap.det (ρ (S.coord d) * R (S.deg d)) = _
  rw [map_mul,det_hat σ U du R b r,mul_one]

end Split
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
