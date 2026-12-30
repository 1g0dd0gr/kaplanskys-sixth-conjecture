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
public import LeanK6.SphereIntegrality.WeightProfiles.ConstantJet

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
open Chart
variable {δ : ℝ} {a b : Γ}

def translate (S : Profile D ρ N) (a : Γ) (f : S.Values ℝ) : S.Values ℝ :=
  fun x i => f (a • x) (S.perm a x i)

theorem translate_chart (a : Γ) (i : S.ι x) (j : S.ι p)
    {w : D.E → D.E} {L : D.E →L[ℝ] D.E} (k : w 0 = 0) (d : HasStrictFDerivAt w L 0)
    (h : ∀ᶠ y in 𝓝 0, a • D.c x y = D.c p (w y)) (e : (S.α p j).comp L = S.α x i) :
    f p j = S.translate a f x i := by
  have := S.plain
  have r := h.self_of_nhds
  rw [D.centre,k,D.centre] at r
  subst p
  have l : w =ᶠ[𝓝 0] Chart.change D (a • x) a x := by
    have c := d.continuousAt.tendsto
    rw [k] at c
    filter_upwards [h,c.eventually (ball_mem_nhds _ (D.pos (a • x)))] with y u v
    exact (Chart.change_at v u).symm
  have m := (d.congr_of_eventuallyEq l).hasFDerivAt.unique (origin D x a).2.1.hasFDerivAt
  rw [m] at e
  have n := S.rotated_inj a x (e.trans (S.perm_form a x i).symm)
  rw [n]; rfl

theorem translate_mul (S : Profile D ρ N) (a b : Γ) (f : S.Values ℝ) :
    S.translate b (S.translate a f) = S.translate (a*b) f := by
  have := S.plain
  funext x i
  obtain ⟨k,h,_,_,e⟩ := origin D x b
  obtain ⟨q,w,_,_,r⟩ := origin D (b • x) a
  let v := Chart.change D (b • x) b x
  let z := Chart.change D (a • b • x) a (b • x)
  have j : HasStrictFDerivAt z (diff D (a • b • x) a (b • x) 0) (v 0) := by
    rw [show v 0 = 0 from k]; exact w
  apply translate_chart (a*b) i (S.perm a (b • x) (S.perm b x i))
    (show (z ∘ v) 0 = 0 by rw [Function.comp_apply,show v 0 = 0 from k];exact q) (j.comp 0 h)
  · have l := h.continuousAt.tendsto
    rw [k] at l
    filter_upwards [e,l.eventually r] with y u t
    rw [mul_smul,u,t]; rfl
  change (S.rotated a (b • x) (S.perm a (b • x) (S.perm b x i))).comp _ = _
  rw [S.perm_form]
  exact S.perm_form _ _ _

theorem translate_one (S : Profile D ρ N) (f : S.Values ℝ) : S.translate 1 f = f := by
  funext x i
  symm
  exact translate_chart 1 i i (w := id) rfl (hasStrictFDerivAt_id _)
    (.of_forall fun y => one_smul _ _) rfl

def beta (S : Profile D ρ N) (δ : ℝ) : S.Values (Covec D.E) := fun x i => bend δ (S.α x i)

def Primitive (S : Profile D ρ N) (δ : ℝ) (f : S.Values ℝ) (p : X) : Prop :=
  let _ := D.top
  ∀ᶠ y in 𝓝 p, S.BranchJet f (S.beta δ) y

def Primitives (S : Profile D ρ N) (δ : ℝ) : Prop := ∀ p, ∃ f, S.Primitive δ f p

theorem beta_move (S : Profile D ρ N) (δ : ℝ) (a : Γ) (x : X) (i : S.ι x) :
    (S.beta δ (a • x) (S.perm a x i)).comp (diff D (a • x) a x 0) = S.beta δ x i := by
  have := S.plain
  have k := (laws (g := a) (mem_ball_self (D.pos (a • x))) (mem_ball_self (D.pos x))
    (by rw [D.centre,D.centre])).2.2.2
  unfold beta
  rw [← S.perm_form a x i,rotated,k]
  ext v
  simp only [ContinuousLinearMap.comp_apply,bend_apply,ContinuousLinearMap.coe_restrictScalars',
    map_smul]

theorem Thin.translate (k : S.Thin f (a • x)) : S.Thin (S.translate a f) x := by
  have := S.plain
  let _ := D.top
  obtain ⟨C,c,h⟩ := k
  refine ⟨C*2,by positivity,?_⟩
  filter_upwards [((D.smul_cont a).tendsto x).eventually h,S.perm_branch a x,shifts D x a]
    with y l b d i j e
  have u := l (S.perm a y i) (S.perm a y j) (by rw [b,b,e])
  rw [S.gap_perm] at u
  rw [mul_assoc C]
  exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d c) (norm_nonneg _))

variable [FiniteDimensional K W]

theorem Primitive.diff (k : S.Primitive δ f p) (h : S.Primitive δ g p) :
    let _ := D.top
    ∀ᶠ y in 𝓝 p, ∀ i, f y i - g y i = f p (S.branch p y i) - g p (S.branch p y i) :=
  branch_diff k h

variable [CharZero K]

theorem move_jet (k : S.BranchJet f (S.beta δ) (a • x)) :
    S.BranchJet (S.translate a f) (S.beta δ) x := by
  have := S.plain
  let _ := D.top
  refine ⟨fun i => ?_,k.thin.translate⟩
  rw [← S.beta_move δ a x i]
  apply (k.deriv (S.perm a x i)).move.congr
  exact (S.mean_covariant x a).mono fun _ h => (h f i).symm

theorem Primitive.translate (k : S.Primitive δ f (a • x)) :
    S.Primitive δ (S.translate a f) x := by
  let _ := D.top
  exact (((D.smul_cont a).tendsto x).eventually k).mono fun _ h => move_jet h

end Profile

end Tilt
end SphereIntegrality
end
