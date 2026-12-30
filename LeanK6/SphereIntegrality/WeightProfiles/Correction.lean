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
public import LeanK6.SphereIntegrality.NormDeformations.RationalPeriods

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
variable {δ ε P : ℝ}
namespace BranchCover
variable (A : S.BranchCover δ)
variable (H : ℝ →ₗ[ℚ] ℝ) {j k : A.base.J}

abbrev u (j : A.base.J) := A.base.share A.cover j

def fix (j : A.base.J) : S.Values ℝ := fun x i =>
  ∑ l ∈ A.base.live x, H (A.c j l x i) * (A.u l).val x

def df (j : A.base.J) : S.Values (Covec D.E) := fun x i =>
  ∑ l ∈ A.base.live x, H (A.c j l x i) • (A.u l).grad x

def adjusted (j : A.base.J) := A.func j + A.fix H j

def slope (j : A.base.J) := S.beta δ + A.df H j

theorem fix_sub (j k : A.base.J) (x : X) (i : S.ι x) :
    A.fix H j x i - A.fix H k x i = H (A.c j k x i) := by
  simp only [fix,← sum_sub_distrib,← sub_mul,← map_sub,A.sub,← mul_sum,u,A.base.share_sum,mul_one]

theorem adjusted_sub (j k : A.base.J) (x : X) (i : S.ι x) :
    A.adjusted H j x i - A.adjusted H k x i = A.c j k x i + H (A.c j k x i) := by
  simp only [adjusted,Pi.add_apply,add_sub_add_comm,A.fix_sub]
  rfl

theorem slope_eq (j k : A.base.J) (x : X) : A.slope H j x = A.slope H k x := by
  funext i
  apply sub_eq_zero.mp
  have eq (a b : ℝ) (d : Covec D.E) : a • d - b • d = (a-b) • d := (sub_smul a b d).symm
  simp only [slope,Pi.add_apply,add_sub_add_comm,sub_self,zero_add,df,← sum_sub_distrib,
    eq,← map_sub,A.sub,← Finset.smul_sum,u,A.base.share_deriv,smul_zero]

theorem adjusted_move (a : Γ) (j : A.base.J) (x : X) (i : S.ι x) :
    A.adjusted H j (a • x) (S.perm a x i) = A.adjusted H (A.base.right a j) x i := by
  have k := congrFun (congrFun (A.move a j) x) i
  change A.func j (a • x) (S.perm a x i) = _ at k
  simp only [adjusted,Pi.add_apply,k]
  congr 1
  unfold fix
  exact sum_bij' (fun l _ => A.base.right a l) (fun l _ => (A.base.right a).symm l)
    (fun l => (A.base.right_mem a x l).mp)
    (fun l m => (A.base.right_mem a x _).mpr (by rwa [Equiv.apply_symm_apply]))
    (fun l _ => (A.base.right a).symm_apply_apply l)
    (fun l _ => (A.base.right a).apply_symm_apply l)
    (fun l _ => by simp only [u,A.c_move,A.base.share_move])

variable [FiniteDimensional K W]

theorem fix_formula (e : j ∈ A.base.live x) :
    let _ := D.top
    ∀ᶠ y in 𝓝 x, ∀ i, A.fix H j y i =
      ∑ l ∈ A.base.live x, H (A.c j l x (S.branch x y i)) * (A.u l).val y := by
  let _ := D.top
  filter_upwards [A.locally x,A.base.live_near x] with y a b i
  unfold fix
  rw [← sum_subset b (f := fun l => H (A.c j l x (S.branch x y i)) * (A.u l).val y)
    (fun l _ n => by rw [u,(A.base.share_zero A.cover n).1,mul_zero])]
  exact sum_congr rfl fun l hl => by rw [a j e l (b hl)]

theorem fix_jet (e : j ∈ A.base.live x) : S.BranchJet (A.fix H j) (A.df H j) x := by
  let _ := D.top
  constructor
  · intro i
    let b := fun l => H (A.c j l x i)
    apply (Deriv.sum (s := A.base.live x) (a := fun l y => b l * (A.u l).val y)
      (l := fun l => b l • (A.u l).grad x) (fun l _ => ((A.u l).deriv x).scale _)).congr
    filter_upwards [A.fix_formula H e,S.bag_nonempty x] with y t m
    symm
    exact mean_fixed _ (m i) fun l hl => by rw [t,hl]
  apply Thin.constant
  filter_upwards [A.fix_formula H e] with y t i l m
  rw [t,t,m]

theorem adjusted_jet (e : j ∈ A.base.live x) : S.BranchJet (A.adjusted H j) (A.slope H j) x := by
  let _ := D.top
  exact (A.prim x j e).self_of_nhds.add (A.fix_jet H e)

end BranchCover
end Profile

end Tilt
end SphereIntegrality
end
