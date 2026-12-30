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

public import LeanK6.Rigidity.HarmonicForms.Holo
public import Mathlib.Tactic.NoncommRing

@[expose] public section

set_option autoImplicit false

/-! §4.1. The pointwise identity for pluriharmonicity. We record the
derivatives of an equivariant harmonic metric at a point of a Kähler
manifold as multilinear maps. The divergence of a one-form built
from these maps is a sum of squares. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Module
open scoped RealInnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

section Rotation
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

variable (W) in
/-- Multiplication by the imaginary unit. -/
def turn : W →ₗ[ℝ] W where
  toFun v := Complex.I • v
  map_add' v w := smul_add _ v w
  map_smul' r v := smul_comm _ r v

theorem turn_apply (v : W) : turn W v = Complex.I • v := rfl

theorem turn_turn (v : W) : turn W (turn W v) = -v := by
  rw [turn_apply,turn_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem turn_inner (v w : W) : ⟪turn W v,turn W w⟫ = ⟪v,w⟫ := by
  rw [real_inner_def,real_inner_def,turn_apply,turn_apply,inner_smul_left,inner_smul_right,
    Complex.conj_I,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

variable (W) in
/-- The standard real orthonormal basis. -/
abbrev bas : OrthonormalBasis (Fin (finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W

/-- The trace of a bilinear map does not depend on the orthonormal basis. -/
theorem rot {V : Type*} [AddCommGroup V] [Module ℝ V] (b : W → W → V)
    (h₁ : ∀ x y w, b (x+y) w = b x w+b y w) (h₂ : ∀ (r : ℝ) x w, b (r • x) w = r • b x w)
    (h₃ : ∀ w x y, b w (x+y) = b w x+b w y) (h₄ : ∀ (r : ℝ) w x, b w (r • x) = r • b w x) :
    ∑ k, b (turn W (bas W k)) (turn W (bas W k)) = ∑ k, b (bas W k) (bas W k) := by
  let B : W →ₗ[ℝ] W →ₗ[ℝ] V := LinearMap.mk₂ ℝ b h₁ h₂ h₃ h₄
  have e : ∀ v w, b v w = ∑ i, ∑ j, (⟪bas W i,v⟫*⟪bas W j,w⟫) • b (bas W i) (bas W j) := by
    intro v w
    change B v w = _
    conv_lhs => rw [← (bas W).sum_repr' v,← (bas W).sum_repr' w]
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]; rfl
  have g : ∀ i j, ∑ k, ⟪bas W i,turn W (bas W k)⟫*⟪bas W j,turn W (bas W k)⟫ =
      ∑ k, ⟪bas W i,bas W k⟫*⟪bas W j,bas W k⟫ := by
    intro i j
    have h : ∀ v k, ⟪v,turn W (bas W k)⟫ = -⟪turn W v,bas W k⟫ := fun v k => by
      rw [← turn_inner v,turn_turn,inner_neg_right]
    simp_rw [h,neg_mul_neg]
    have p : ∀ v w : W, ∑ k, ⟪v,bas W k⟫*⟪w,bas W k⟫ = ⟪v,w⟫ := fun v w => by
      rw [← (bas W).sum_inner_mul_inner v w]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm w]
    rw [p,p,turn_inner]
  have all : ∀ v : Fin (finrank ℝ W) → W, ∑ k, b (v k) (v k) =
      ∑ i, ∑ j, (∑ k, ⟪bas W i,v k⟫*⟪bas W j,v k⟫) • b (bas W i) (bas W j) := by
    intro v
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_congr rfl fun k _ => e (v k) (v k),Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [all,all]
  simp_rw [g]

/-- A form of the invariance for one argument. -/
theorem rot_one {V : Type*} [AddCommGroup V] [Module ℝ V] (b : W → W → V)
    (h₁ : ∀ x y w, b (x+y) w = b x w+b y w) (h₂ : ∀ (r : ℝ) x w, b (r • x) w = r • b x w)
    (h₃ : ∀ w x y, b w (x+y) = b w x+b w y) (h₄ : ∀ (r : ℝ) w x, b w (r • x) = r • b w x) :
    ∑ k, b (turn W (bas W k)) (bas W k) = -∑ k, b (bas W k) (turn W (bas W k)) := by
  have h := rot (fun v w => b v (turn W w)) (fun x y w => h₁ _ _ _) (fun r x w => h₂ _ _ _)
    (fun w x y => by rw [map_add,h₃]) (fun r w x => by rw [map_smul,h₄])
  simp only [turn_turn] at h
  rw [← h,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := h₄ (-1) (turn W (bas W k)) (bas W k)
  rw [neg_one_smul,neg_one_smul] at this
  rw [this,neg_neg]
end Rotation

section Identity
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {A : Type*} [Ring A] [Algebra ℝ A]

/-- The derivatives up to second order of the logarithmic derivative of an
equivariant harmonic metric at the centre of a normal chart. -/
structure Jet (W A : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [Ring A] [Algebra ℝ A] where
  P : W →ₗ[ℝ] A
  D : W →ₗ[ℝ] W →ₗ[ℝ] A
  D2 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] A
  curl : ∀ v w, D v w-D w v = P w*P v-P v*P w
  curl2 : ∀ m v w, D2 m v w-D2 m w v = (D m w*P v+P w*D m v)-(D m v*P w+P v*D m w)
  symm : ∀ m v w, D2 m v w = D2 v m w

namespace Jet
variable (j : Jet W A)

/-- The covariant derivative of the logarithmic derivative. -/
def B : W →ₗ[ℝ] W →ₗ[ℝ] A := (1/2 : ℝ) • (j.D+j.D.flip)

/-- The derivative of `B`. -/
def N (m : W) : W →ₗ[ℝ] W →ₗ[ℝ] A := (1/2 : ℝ) • (j.D2 m+(j.D2 m).flip)

/-- The part of type (1,1) of `B`. -/
def T : W →ₗ[ℝ] W →ₗ[ℝ] A := (1/2 : ℝ) • (j.B+j.B.compl₁₂ (turn W) (turn W))

/-- The derivative of `T`. -/
def M (m : W) : W →ₗ[ℝ] W →ₗ[ℝ] A := (1/2 : ℝ) • (j.N m+(j.N m).compl₁₂ (turn W) (turn W))

/-- The commutators. -/
def C : W →ₗ[ℝ] W →ₗ[ℝ] A :=
  (LinearMap.mul ℝ A).compl₁₂ j.P j.P-((LinearMap.mul ℝ A).compl₁₂ j.P j.P).flip

/-- The part of type (2,0) and (0,2) of the commutators. -/
def C' : W →ₗ[ℝ] W →ₗ[ℝ] A := (1/2 : ℝ) • (j.C-j.C.compl₁₂ (turn W) (turn W))

theorem B_apply (v w : W) : j.B v w = (1/2 : ℝ) • (j.D v w+j.D w v) := rfl
theorem N_apply (m v w : W) : j.N m v w = (1/2 : ℝ) • (j.D2 m v w+j.D2 m w v) := rfl
theorem T_apply (v w : W) : j.T v w = (1/2 : ℝ) • (j.B v w+j.B (turn W v) (turn W w)) := rfl
theorem M_apply (m v w : W) :
    j.M m v w = (1/2 : ℝ) • (j.N m v w+j.N m (turn W v) (turn W w)) := rfl
theorem C_apply (v w : W) : j.C v w = j.P v*j.P w-j.P w*j.P v := rfl
theorem C'_apply (v w : W) : j.C' v w = (1/2 : ℝ) • (j.C v w-j.C (turn W v) (turn W w)) := rfl

theorem B_symm (v w : W) : j.B v w = j.B w v := by rw [B_apply,B_apply,add_comm]

theorem N_symm (m v w : W) : j.N m v w = j.N m w v := by rw [N_apply,N_apply,add_comm]

theorem D_eq (v w : W) : j.D v w = j.B v w-(1/2 : ℝ) • j.C v w := by
  have h := j.curl v w
  have : j.D w v = j.D v w-(j.P w*j.P v-j.P v*j.P w) := by rw [← h]; abel
  rw [B_apply,C_apply,this]; module

/-- The covariant derivative of `B`. -/
def G (m v w : W) : A := j.N m v w+(1/2 : ℝ) • (j.P m*j.B v w-j.B v w*j.P m)

theorem G_symm (m v w : W) : j.G m v w = j.G m w v := by rw [G,G,N_symm,B_symm]

/-- The Ricci identity. -/
theorem ricci (m l k : W) :
    j.G m l k-j.G l m k = -(1/4 : ℝ) • (j.C m l*j.P k-j.P k*j.C m l) := by
  have e₁ : j.D2 m k l = j.D2 m l k-((j.D m k*j.P l+j.P k*j.D m l)-(j.D m l*j.P k+j.P l*j.D m k)) := by
    rw [← j.curl2]; abel
  have e₂ : j.D2 l k m = j.D2 l m k-((j.D l k*j.P m+j.P k*j.D l m)-(j.D l m*j.P k+j.P m*j.D l k)) := by
    rw [← j.curl2]; abel
  have e₃ : j.D l m = j.D m l-(j.P l*j.P m-j.P m*j.P l) := by rw [← j.curl]; abel
  have e₄ : j.D k l = j.D l k-(j.P k*j.P l-j.P l*j.P k) := by rw [← j.curl]; abel
  have e₅ : j.D k m = j.D m k-(j.P k*j.P m-j.P m*j.P k) := by rw [← j.curl]; abel
  rw [G,G,N_apply,N_apply,B_apply,B_apply,C_apply,e₁,e₂,e₃,e₄,e₅,j.symm l m k]
  simp only [mul_add,add_mul,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,
    mul_assoc]
  module

variable (h1 : ∑ k, j.D (bas W k) (bas W k) = 0)
  (h2 : ∀ m, ∑ k, j.D2 m (bas W k) (bas W k) = 0)
include h1 h2

theorem G_trace (m : W) : ∑ l, j.G m (bas W l) (bas W l) = 0 := by
  have e : ∀ l, j.G m (bas W l) (bas W l) = j.D2 m (bas W l) (bas W l)+
      (1/2 : ℝ) • (j.P m*j.D (bas W l) (bas W l)-j.D (bas W l) (bas W l)*j.P m) := fun l => by
    have a : j.B (bas W l) (bas W l) = j.D (bas W l) (bas W l) := by rw [B_apply]; module
    have b : j.N m (bas W l) (bas W l) = j.D2 m (bas W l) (bas W l) := by rw [N_apply]; module
    rw [G,a,b]
  rw [Finset.sum_congr rfl fun l _ => e l,Finset.sum_add_distrib,h2,← Finset.smul_sum,
    Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,h1,mul_zero,zero_mul,sub_zero,
    smul_zero,add_zero]

theorem G_first (k : W) : ∑ l, j.G (bas W l) k (bas W l) =
    ∑ l, -(1/4 : ℝ) • (j.C (bas W l) k*j.P (bas W l)-j.P (bas W l)*j.C (bas W l) k) := by
  have e : ∀ l, j.G (bas W l) k (bas W l) = j.G k (bas W l) (bas W l)+
      -(1/4 : ℝ) • (j.C (bas W l) k*j.P (bas W l)-j.P (bas W l)*j.C (bas W l) k) := fun l => by
    rw [← j.ricci]; abel
  rw [Finset.sum_congr rfl fun l _ => e l,Finset.sum_add_distrib,j.G_trace h1 h2,zero_add]

omit h1 h2 in
theorem G_second (w : W) : ∑ l, j.G (bas W l) (turn W (bas W l)) w =
    ∑ l, -(1/8 : ℝ) • (j.C (bas W l) (turn W (bas W l))*j.P w-
      j.P w*j.C (bas W l) (turn W (bas W l))) := by
  have r := rot_one (W := W) (fun v u => j.G v u w)
    (fun x y u => by
      simp only [G,N_apply,B_apply,map_add,LinearMap.add_apply,mul_add,add_mul,smul_add,smul_sub]
      module)
    (fun r x u => by
      simp only [G,N_apply,B_apply,map_smul,LinearMap.smul_apply,mul_add,add_mul,smul_add,
        smul_mul_assoc,mul_smul_comm,smul_sub]
      module)
    (fun u x y => by
      simp only [G,N_apply,B_apply,map_add,LinearMap.add_apply,mul_add,add_mul,smul_add,smul_sub]
      module)
    (fun r u x => by
      simp only [G,N_apply,B_apply,map_smul,LinearMap.smul_apply,mul_add,add_mul,smul_add,
        smul_mul_assoc,mul_smul_comm,smul_sub]
      module)
  have s : ∑ l, (j.G (bas W l) (turn W (bas W l)) w-j.G (turn W (bas W l)) (bas W l) w) =
      ∑ l, -(1/4 : ℝ) • (j.C (bas W l) (turn W (bas W l))*j.P w-
        j.P w*j.C (bas W l) (turn W (bas W l))) :=
    Finset.sum_congr rfl fun l _ => j.ricci _ _ _
  rw [Finset.sum_sub_distrib,r,sub_neg_eq_add,← two_smul ℝ] at s
  have t := congrArg (fun x : A => (1/2 : ℝ) • x) s
  beta_reduce at t
  rw [smul_smul,show (1/2 : ℝ)*2 = 1 by norm_num,one_smul,Finset.smul_sum] at t
  rw [t]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]; norm_num

section Trace
variable (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
include hτ

omit h1 h2 in
theorem trace_ad (x y z : A) : τ ((x*y-y*x)*z) = τ (x*(y*z-z*y)) := by
  rw [sub_mul,mul_sub,map_sub,map_sub,mul_assoc,hτ (y*x) z,← mul_assoc z y x,hτ (z*y) x]

/-- The sum of the first terms of the divergence. -/
theorem first_terms (w : W) : τ ((∑ l, (1/2 : ℝ) • (j.G (bas W l) w (bas W l)+
      j.G (bas W l) (turn W w) (turn W (bas W l))))*j.P w) =
    -(1/8 : ℝ)*∑ l, τ (j.C (bas W l) w*j.C (bas W l) w)+
      (1/16 : ℝ)*∑ l, τ (j.C (bas W l) (turn W (bas W l))*j.C w (turn W w)) := by
  have e : ∑ l, (1/2 : ℝ) • (j.G (bas W l) w (bas W l)+
      j.G (bas W l) (turn W w) (turn W (bas W l))) =
      ∑ l, (-(1/8 : ℝ) • (j.C (bas W l) w*j.P (bas W l)-j.P (bas W l)*j.C (bas W l) w)+
        -(1/16 : ℝ) • (j.C (bas W l) (turn W (bas W l))*j.P (turn W w)-
          j.P (turn W w)*j.C (bas W l) (turn W (bas W l)))) := by
    have g : ∀ l, j.G (bas W l) (turn W w) (turn W (bas W l)) =
        j.G (bas W l) (turn W (bas W l)) (turn W w) := fun l => j.G_symm _ _ _
    rw [← Finset.smul_sum,Finset.sum_add_distrib,j.G_first h1 h2,
      Finset.sum_congr rfl fun l _ => g l,j.G_second,← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    module
  rw [e,Finset.sum_mul,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,map_smul,trace_ad τ hτ,
    trace_ad τ hτ,smul_eq_mul,smul_eq_mul]
  have a : j.P (bas W l)*j.P w-j.P w*j.P (bas W l) = j.C (bas W l) w := rfl
  have b : j.P (turn W w)*j.P w-j.P w*j.P (turn W w) = -j.C w (turn W w) := by
    rw [C_apply]; abel
  rw [a,b,mul_neg,map_neg]; ring

omit h1 h2 in
/-- The divergence in covariant form. -/
theorem covariant (k l : W) : τ (j.M l k l*j.P k)+τ (j.T k l*j.D l k) =
    τ ((1/2 : ℝ) • (j.G l k l+j.G l (turn W k) (turn W l))*j.P k)+τ (j.T k l*j.B k l) := by
  have g : (1/2 : ℝ) • (j.G l k l+j.G l (turn W k) (turn W l)) =
      j.M l k l+(1/2 : ℝ) • (j.P l*j.T k l-j.T k l*j.P l) := by
    rw [G,G,M_apply,T_apply]
    simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
    module
  have c := trace_ad τ hτ (j.P l) (j.T k l) (j.P k)
  have c' := hτ (j.P l) (j.T k l*j.P k-j.P k*j.T k l)
  have d : j.C l k = j.P l*j.P k-j.P k*j.P l := rfl
  have e : τ ((j.P l*j.T k l-j.T k l*j.P l)*j.P k) = -τ (j.T k l*j.C l k) := by
    rw [d]
    have : (j.P l*j.T k l-j.T k l*j.P l) = -(j.T k l*j.P l-j.P l*j.T k l) := by abel
    rw [this,neg_mul,map_neg,trace_ad τ hτ]
  rw [g,add_mul,smul_mul_assoc,map_add,map_smul,e,D_eq,B_symm j l k,mul_sub,map_sub,
    mul_smul_comm,map_smul,smul_eq_mul,smul_eq_mul]
  ring

omit h1 h2 hτ in
theorem T_turn (v w : W) : j.T (turn W v) (turn W w) = j.T v w := by
  rw [T_apply,T_apply,turn_turn,turn_turn]
  simp only [map_neg,LinearMap.neg_apply,neg_neg]
  rw [add_comm]

omit h1 h2 hτ in
/-- The double sum over the basis and its image under the imaginary unit. -/
theorem rot_two (b c : W →ₗ[ℝ] W →ₗ[ℝ] A) :
    ∑ k, ∑ l, τ (b (turn W (bas W k)) (turn W (bas W l))*c (turn W (bas W k)) (turn W (bas W l))) =
      ∑ k, ∑ l, τ (b (bas W k) (bas W l)*c (bas W k) (bas W l)) := by
  have e₁ : ∀ v, ∑ l, τ (b v (turn W (bas W l))*c v (turn W (bas W l))) =
      ∑ l, τ (b v (bas W l)*c v (bas W l)) := fun v =>
    rot (W := W) (fun x y => τ (b v x*c v y))
      (fun x y w => by rw [map_add,add_mul,map_add])
      (fun r x w => by rw [map_smul,smul_mul_assoc,map_smul])
      (fun w x y => by rw [map_add,mul_add,map_add])
      (fun r w x => by rw [map_smul,mul_smul_comm,map_smul])
  simp_rw [e₁]
  exact rot (W := W) (fun x y => ∑ l, τ (b x (bas W l)*c y (bas W l)))
    (fun x y w => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [map_add,LinearMap.add_apply,add_mul,map_add])
    (fun r x w => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul,LinearMap.smul_apply,smul_mul_assoc,map_smul])
    (fun w x y => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [map_add,LinearMap.add_apply,mul_add,map_add])
    (fun r w x => by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul,LinearMap.smul_apply,mul_smul_comm,map_smul])

omit h1 h2 hτ in
theorem square_T : ∑ k, ∑ l, τ (j.T (bas W k) (bas W l)*j.B (bas W k) (bas W l)) =
    ∑ k, ∑ l, τ (j.T (bas W k) (bas W l)*j.T (bas W k) (bas W l)) := by
  have r := rot_two τ j.T j.B
  simp_rw [T_turn] at r
  have e : ∀ k l, τ (j.T (bas W k) (bas W l)*j.T (bas W k) (bas W l)) =
      (1/2 : ℝ)*τ (j.T (bas W k) (bas W l)*j.B (bas W k) (bas W l))+
      (1/2 : ℝ)*τ (j.T (bas W k) (bas W l)*j.B (turn W (bas W k)) (turn W (bas W l))) := by
    intro k l
    have t : j.T (bas W k) (bas W l)*j.T (bas W k) (bas W l) = j.T (bas W k) (bas W l)*
      ((1/2 : ℝ) • (j.B (bas W k) (bas W l)+j.B (turn W (bas W k)) (turn W (bas W l)))) := rfl
    rw [t,mul_smul_comm,mul_add,map_smul,map_add,smul_eq_mul]; ring
  simp_rw [e,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [r]; ring

omit h1 h2 hτ in
theorem C_symm (v w : W) : j.C v w = -j.C w v := by rw [C_apply,C_apply,neg_sub]

omit h1 h2 in
theorem jacobi_one (x y z w : A) : τ ((x*y-y*x)*(z*w-w*z)) =
    τ ((w*x-x*w)*(y*z-z*y))+τ ((x*z-z*x)*(y*w-w*y)) := by
  simp only [sub_mul,mul_sub,map_sub]
  have e₁ := hτ w (x*(y*z))
  have e₂ := hτ w (x*(z*y))
  have e₃ := hτ (y*x*z) w
  have e₄ := hτ (z*x*y) w
  have e₅ := hτ (y*x*w) z
  have e₆ := hτ (z*x*w) y
  simp only [mul_assoc] at *
  have f₁ := hτ y (x*(w*z))
  have f₂ := hτ z (x*(w*y))
  have f₃ := hτ y (x*(z*w))
  have f₄ := hτ z (x*(y*w))
  simp only [mul_assoc] at *
  linarith

omit h1 h2 in
/-- The Jacobi identity for the sum of the commutators. -/
theorem jacobi : ∑ k, ∑ l, τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l))) =
    (1/2 : ℝ)*∑ k, ∑ l, τ (j.C (bas W l) (turn W (bas W l))*j.C (bas W k) (turn W (bas W k))) := by
  have e : ∀ k l, τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l))) =
      τ (j.C (turn W (bas W l)) (bas W k)*j.C (bas W l) (turn W (bas W k)))+
        τ (j.C (bas W l) (turn W (bas W l))*j.C (bas W k) (turn W (bas W k))) := fun k l => by
    rw [hτ (j.C (bas W l) (turn W (bas W l)))]
    exact jacobi_one τ hτ _ _ _ _
  have r : ∀ k, ∑ l, τ (j.C (turn W (bas W l)) (bas W k)*j.C (bas W l) (turn W (bas W k))) =
      -∑ l, τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l))) := by
    intro k
    rw [← rot (W := W) (fun x y => τ (j.C (turn W x) (bas W k)*j.C y (turn W (bas W k))))
      (fun x y w => by rw [map_add,map_add,LinearMap.add_apply,add_mul,map_add])
      (fun r x w => by rw [map_smul,map_smul,LinearMap.smul_apply,smul_mul_assoc,map_smul])
      (fun w x y => by rw [map_add,LinearMap.add_apply,mul_add,map_add])
      (fun r w x => by rw [map_smul,LinearMap.smul_apply,mul_smul_comm,map_smul]),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [turn_turn,map_neg,LinearMap.neg_apply,j.C_symm (bas W l) (bas W k),neg_neg,
      j.C_symm (turn W (bas W l)) (turn W (bas W k)),mul_neg,map_neg]
  have s : ∑ k, ∑ l, τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l))) =
      -∑ k, ∑ l, τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l)))+
        ∑ k, ∑ l, τ (j.C (bas W l) (turn W (bas W l))*j.C (bas W k) (turn W (bas W k))) := by
    conv_lhs => rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => e k l]
    simp_rw [Finset.sum_add_distrib,r]
    rw [Finset.sum_neg_distrib]
  linarith

omit h1 h2 in
theorem square_C : ∑ k, ∑ l, τ (j.C' (bas W k) (bas W l)*j.C' (bas W k) (bas W l)) =
    (1/2 : ℝ)*∑ k, ∑ l, τ (j.C (bas W l) (bas W k)*j.C (bas W l) (bas W k))-
      (1/4 : ℝ)*∑ k, ∑ l, τ (j.C (bas W l) (turn W (bas W l))*j.C (bas W k) (turn W (bas W k))) := by
  have r := rot_two τ j.C j.C
  have h := j.jacobi τ hτ
  have e : ∀ k l, τ (j.C' (bas W k) (bas W l)*j.C' (bas W k) (bas W l)) =
      (1/4 : ℝ)*τ (j.C (bas W k) (bas W l)*j.C (bas W k) (bas W l))+
      (1/4 : ℝ)*τ (j.C (turn W (bas W k)) (turn W (bas W l))*
        j.C (turn W (bas W k)) (turn W (bas W l)))-
      (1/2 : ℝ)*τ (j.C (bas W k) (bas W l)*j.C (turn W (bas W k)) (turn W (bas W l))) := by
    intro k l
    rw [C'_apply,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,sub_mul,mul_sub,mul_sub,map_sub,
      map_sub,map_sub,hτ (j.C (turn W (bas W k)) (turn W (bas W l))) (j.C (bas W k) (bas W l)),
      smul_eq_mul,smul_eq_mul]
    ring
  have c : ∑ k, ∑ l, τ (j.C (bas W l) (bas W k)*j.C (bas W l) (bas W k)) =
      ∑ k, ∑ l, τ (j.C (bas W k) (bas W l)*j.C (bas W k) (bas W l)) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [j.C_symm (bas W l) (bas W k),neg_mul_neg]
  simp_rw [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [r,h,c]; ring

/-- The divergence of the one-form is a sum of squares. -/
theorem siu : ∑ k, ∑ l, (τ (j.M (bas W l) (bas W k) (bas W l)*j.P (bas W k))+
      τ (j.T (bas W k) (bas W l)*j.D (bas W l) (bas W k))) =
    ∑ k, ∑ l, τ (j.T (bas W k) (bas W l)*j.T (bas W k) (bas W l))-
      (1/4 : ℝ)*∑ k, ∑ l, τ (j.C' (bas W k) (bas W l)*j.C' (bas W k) (bas W l)) := by
  have a : ∀ k, ∑ l, τ ((1/2 : ℝ) • (j.G (bas W l) (bas W k) (bas W l)+
      j.G (bas W l) (turn W (bas W k)) (turn W (bas W l)))*j.P (bas W k)) =
      -(1/8 : ℝ)*∑ l, τ (j.C (bas W l) (bas W k)*j.C (bas W l) (bas W k))+
      (1/16 : ℝ)*∑ l, τ (j.C (bas W l) (turn W (bas W l))*j.C (bas W k) (turn W (bas W k))) :=
    fun k => by rw [← j.first_terms h1 h2 τ hτ,Finset.sum_mul,map_sum]
  simp_rw [j.covariant τ hτ,Finset.sum_add_distrib,a]
  rw [j.square_T τ,j.square_C τ hτ,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  ring
end Trace
end Jet
end Identity

section Affine
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives up to third order of an affinely equivariant harmonic
function at the centre of a normal chart, with those of the metric. -/
structure AffineJet (W E : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : W →ₗ[ℝ] (E →L[ℝ] E)
  D : W →ₗ[ℝ] W →ₗ[ℝ] (E →L[ℝ] E)
  b : W →ₗ[ℝ] E
  Db : W →ₗ[ℝ] W →ₗ[ℝ] E
  D2b : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] E
  symm : ∀ v w, Db v w = Db w v
  symm₁ : ∀ m v w, D2b m v w = D2b v m w
  symm₂ : ∀ m v w, D2b m v w = D2b m w v

namespace AffineJet
variable (j : AffineJet W E)

/-- The part of type (1,1) of the covariant derivative. -/
def R (v w : W) : E := (1/2 : ℝ) • (j.Db v w+j.Q w (j.b v)+
  (j.Db (turn W v) (turn W w)+j.Q (turn W v) (j.b (turn W w))))

/-- The derivative of `R`. -/
def R' (m v w : W) : E := (1/2 : ℝ) • (j.D2b m v w+(j.D m w (j.b v)+j.Q w (j.Db m v))+
  (j.D2b m (turn W v) (turn W w)+
    (j.D m (turn W v) (j.b (turn W w))+j.Q (turn W v) (j.Db m (turn W w)))))

variable (h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
  (hQ : ∀ u v w, h (j.Q u v) w = h v (j.Q u w))
  (hD : ∀ v w, j.D (turn W v) (turn W w) = -j.D w v)
  (h2 : ∀ m, ∑ k, (j.D2b m (bas W k) (bas W k)+(j.D m (bas W k) (j.b (bas W k))+
    j.Q (bas W k) (j.Db m (bas W k)))) = 0)

include hD in
theorem D_trace : ∑ k, j.D (bas W k) (bas W k) = 0 := by
  have r := rot (W := W) (fun x y => j.D x y) (fun x y w => by rw [map_add,LinearMap.add_apply])
    (fun r x w => by rw [map_smul,LinearMap.smul_apply]) (fun w x y => by rw [map_add])
    (fun r w x => by rw [map_smul])
  simp_rw [hD] at r
  rw [Finset.sum_neg_distrib] at r
  have t : (2 : ℝ) • ∑ k, j.D (bas W k) (bas W k) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← r]; exact neg_add_cancel _
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

/-- A symmetric bilinear map has trace zero against the imaginary unit. -/
theorem rot_symm {V : Type*} [AddCommGroup V] [Module ℝ V] (c : W →ₗ[ℝ] W →ₗ[ℝ] V)
    (hc : ∀ v w, c v w = c w v) : ∑ k, c (bas W k) (turn W (bas W k)) = 0 := by
  have r := rot_one (W := W) (fun x y => c x y) (fun x y w => by rw [map_add,LinearMap.add_apply])
    (fun r x w => by rw [map_smul,LinearMap.smul_apply]) (fun w x y => by rw [map_add])
    (fun r w x => by rw [map_smul])
  simp_rw [hc (turn W _)] at r
  have t : (2 : ℝ) • ∑ k, c (bas W k) (turn W (bas W k)) = 0 := by
    rw [two_smul]; nth_rewrite 1 [r]; exact neg_add_cancel _
  exact (smul_eq_zero.mp t).resolve_left two_ne_zero

include hD h2 in
/-- The derivative of `R`, after the harmonic equation. -/
theorem R'_trace (v : W) : ∑ l, j.R' (bas W l) v (bas W l) = (1/2 : ℝ) • ∑ l,
    (j.D (bas W l) (turn W v) (j.b (turn W (bas W l)))-j.D v (bas W l) (j.b (bas W l))) := by
  have a₁ : ∑ l, j.D2b (bas W l) (turn W v) (turn W (bas W l)) = 0 := by
    simp_rw [fun l => j.symm₁ (bas W l) (turn W v) (turn W (bas W l))]
    exact rot_symm (j.D2b (turn W v)) (j.symm₂ _)
  have a₂ : ∑ l, j.Q (turn W v) (j.Db (bas W l) (turn W (bas W l))) = 0 := by
    rw [← map_sum,rot_symm j.Db j.symm,map_zero]
  have a₃ : ∑ l, j.D (bas W l) (bas W l) (j.b v) = 0 := by
    have := congrArg (fun T : E →L[ℝ] E => T (j.b v)) (j.D_trace hD)
    simpa only [sum_apply,zero_apply] using this
  have a₄ := h2 v
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at a₄
  have a₅ : ∑ l, j.D2b (bas W l) v (bas W l) = ∑ l, j.D2b v (bas W l) (bas W l) :=
    Finset.sum_congr rfl fun l _ => j.symm₁ _ _ _
  have a₆ : ∑ l, j.Q (bas W l) (j.Db (bas W l) v) = ∑ l, j.Q (bas W l) (j.Db v (bas W l)) :=
    Finset.sum_congr rfl fun l _ => by rw [j.symm]
  simp only [R']
  rw [← Finset.smul_sum]
  congr 1
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [a₁,a₂,a₃,a₅,a₆,eq_neg_of_add_eq_zero_left a₄]
  abel

include hD h2 in
theorem R'_zero : ∑ k, ∑ l, h (j.R' (bas W l) (bas W k) (bas W l)) (j.b (bas W k)) = 0 := by
  have e : ∀ k, ∑ l, h (j.R' (bas W l) (bas W k) (bas W l)) (j.b (bas W k)) =
      (1/2 : ℝ)*(∑ l, h (j.D (bas W l) (turn W (bas W k)) (j.b (turn W (bas W l)))) (j.b (bas W k))-
        ∑ l, h (j.D (bas W k) (bas W l) (j.b (bas W l))) (j.b (bas W k))) := by
    intro k
    rw [← LinearMap.sum_apply,← map_sum,j.R'_trace hD h2,map_smul,LinearMap.smul_apply,
      smul_eq_mul,map_sum,LinearMap.sum_apply,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [map_sub,LinearMap.sub_apply]
  simp_rw [e]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  have s₁ : ∑ k, ∑ l, h (j.D (bas W l) (turn W (bas W k)) (j.b (turn W (bas W l))))
      (j.b (bas W k)) = ∑ k, ∑ l, h (j.D (turn W (bas W k)) (turn W (bas W l))
        (j.b (turn W (bas W l)))) (j.b (turn W (bas W k))) := by
    have r := rot_one (W := W) (fun x y => ∑ l, h (j.D (bas W l) x (j.b (turn W (bas W l))))
        (j.b y))
      (fun x y w => by simp only [map_add,add_apply,LinearMap.add_apply,Finset.sum_add_distrib])
      (fun r x w => by
        simp only [map_smul,smul_apply,LinearMap.smul_apply,Finset.smul_sum])
      (fun w x y => by simp only [map_add,Finset.sum_add_distrib])
      (fun r w x => by simp only [map_smul,Finset.smul_sum])
    rw [r,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hD,neg_apply,map_neg,LinearMap.neg_apply]
  have s₂ : ∑ k, ∑ l, h (j.D (turn W (bas W k)) (turn W (bas W l)) (j.b (turn W (bas W l))))
      (j.b (turn W (bas W k))) =
      ∑ k, ∑ l, h (j.D (bas W k) (bas W l) (j.b (bas W l))) (j.b (bas W k)) := by
    have r : ∀ v, ∑ l, h (j.D v (turn W (bas W l)) (j.b (turn W (bas W l)))) (j.b v) =
        ∑ l, h (j.D v (bas W l) (j.b (bas W l))) (j.b v) := fun v =>
      rot (W := W) (fun x y => h (j.D v x (j.b y)) (j.b v))
        (fun x y w => by simp only [map_add,add_apply,LinearMap.add_apply])
        (fun r x w => by simp only [map_smul,smul_apply,LinearMap.smul_apply])
        (fun w x y => by simp only [map_add,LinearMap.add_apply])
        (fun r w x => by simp only [map_smul,LinearMap.smul_apply])
    simp_rw [r]
    exact rot (W := W) (fun x y => ∑ l, h (j.D x (bas W l) (j.b (bas W l))) (j.b y))
      (fun x y w => by simp only [map_add,add_apply,LinearMap.add_apply,Finset.sum_add_distrib])
      (fun r x w => by simp only [map_smul,smul_apply,LinearMap.smul_apply,Finset.smul_sum])
      (fun w x y => by simp only [map_add,Finset.sum_add_distrib])
      (fun r w x => by simp only [map_smul,Finset.smul_sum])
  rw [s₁,s₂,sub_self,mul_zero]

/-- The covariant derivative with the order of the arguments of `R`. -/
def Y (v w : W) : E := j.Db v w+j.Q w (j.b v)

theorem R_eq (v w : W) : j.R v w = (1/2 : ℝ) • (j.Y v w+j.Y (turn W w) (turn W v)) := by
  rw [R,Y,Y,j.symm (turn W v) (turn W w)]

theorem R_turn (v w : W) : j.R (turn W w) (turn W v) = j.R v w := by
  have e : j.Y (turn W (turn W v)) (turn W (turn W w)) = j.Y v w := by
    simp only [Y,turn_turn,map_neg,LinearMap.neg_apply,neg_apply,neg_neg]
  rw [R_eq,R_eq,e,add_comm]

/-- `Y` as a bilinear map. -/
def YL : W →ₗ[ℝ] W →ₗ[ℝ] E := LinearMap.mk₂ ℝ j.Y
  (fun x y w => by simp only [Y,map_add,LinearMap.add_apply]; abel)
  (fun r x w => by simp only [Y,map_smul,LinearMap.smul_apply,smul_add])
  (fun w x y => by simp only [Y,map_add,add_apply]; abel)
  (fun r w x => by simp only [Y,map_smul,smul_apply,smul_add])

/-- `R` as a bilinear map. -/
def RL : W →ₗ[ℝ] W →ₗ[ℝ] E := LinearMap.mk₂ ℝ j.R
  (fun x y w => by simp only [R,map_add,LinearMap.add_apply,add_apply]; module)
  (fun r x w => by simp only [R,map_smul,LinearMap.smul_apply,smul_apply]; module)
  (fun w x y => by simp only [R,map_add,add_apply]; module)
  (fun r w x => by simp only [R,map_smul,smul_apply]; module)

/-- The double sum over the basis and its image under the imaginary unit. -/
theorem pair_two (h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b c : W →ₗ[ℝ] W →ₗ[ℝ] E) :
    ∑ k, ∑ l, h (b (turn W (bas W k)) (turn W (bas W l))) (c (turn W (bas W k)) (turn W (bas W l))) =
      ∑ k, ∑ l, h (b (bas W k) (bas W l)) (c (bas W k) (bas W l)) := by
  have e₁ : ∀ v, ∑ l, h (b v (turn W (bas W l))) (c v (turn W (bas W l))) =
      ∑ l, h (b v (bas W l)) (c v (bas W l)) := fun v =>
    rot (W := W) (fun x y => h (b v x) (c v y))
      (fun x y w => by simp only [map_add,LinearMap.add_apply])
      (fun r x w => by simp only [map_smul,LinearMap.smul_apply])
      (fun w x y => by simp only [map_add])
      (fun r w x => by simp only [map_smul])
  simp_rw [e₁]
  exact rot (W := W) (fun x y => ∑ l, h (b x (bas W l)) (c y (bas W l)))
    (fun x y w => by simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib])
    (fun r x w => by simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum])
    (fun w x y => by simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib])
    (fun r w x => by simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum])

include hQ hD h2 in
/-- The divergence of the one-form built from `R` is the square of `R`. -/
theorem square : ∑ k, ∑ l, (h (j.Q (bas W l) (j.R (bas W k) (bas W l))) (j.b (bas W k))+
    h (j.R' (bas W l) (bas W k) (bas W l)) (j.b (bas W k))+
      h (j.R (bas W k) (bas W l)) (j.Db (bas W l) (bas W k))) =
    ∑ k, ∑ l, h (j.R (bas W k) (bas W l)) (j.R (bas W k) (bas W l)) := by
  have e₁ : ∀ k l, h (j.Q (bas W l) (j.R (bas W k) (bas W l))) (j.b (bas W k))+
      h (j.R' (bas W l) (bas W k) (bas W l)) (j.b (bas W k))+
        h (j.R (bas W k) (bas W l)) (j.Db (bas W l) (bas W k)) =
      h (j.R (bas W k) (bas W l)) (j.Y (bas W k) (bas W l))+
        h (j.R' (bas W l) (bas W k) (bas W l)) (j.b (bas W k)) := fun k l => by
    rw [hQ,Y,map_add,j.symm (bas W l)]; ring
  have e₂ : ∀ k l, h (j.R (bas W k) (bas W l)) (j.R (bas W k) (bas W l)) =
      (1/2 : ℝ)*h (j.R (bas W k) (bas W l)) (j.Y (bas W k) (bas W l))+
      (1/2 : ℝ)*h (j.R (turn W (bas W l)) (turn W (bas W k)))
        (j.Y (turn W (bas W l)) (turn W (bas W k))) := fun k l => by
    rw [R_turn]
    have t : h (j.R (bas W k) (bas W l)) (j.R (bas W k) (bas W l)) = h (j.R (bas W k) (bas W l))
      ((1/2 : ℝ) • (j.Y (bas W k) (bas W l)+j.Y (turn W (bas W l)) (turn W (bas W k)))) :=
      congrArg _ (j.R_eq _ _)
    rw [t,map_smul,map_add,smul_eq_mul]; ring
  have r := pair_two h j.RL j.YL
  rw [Finset.sum_comm] at r
  simp_rw [e₁,e₂,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [j.R'_zero h hD h2,add_zero]
  change _ = _+(1/2 : ℝ)*∑ k, ∑ l, h (j.RL (turn W (bas W l)) (turn W (bas W k)))
    (j.YL (turn W (bas W l)) (turn W (bas W k)))
  rw [r]
  change _ = _+(1/2 : ℝ)*∑ k, ∑ l, h (j.R (bas W k) (bas W l)) (j.Y (bas W k) (bas W l))
  ring
end AffineJet
end Affine

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
