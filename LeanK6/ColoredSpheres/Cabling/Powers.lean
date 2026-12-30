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

public import LeanK6.ColoredSpheres.Cabling.Radical

@[expose] public section

set_option autoImplicit false

/-! §4.1. The tensor powers of a Hopf algebra with the elements of the
motions of the strands, the maps which double a strand or add one, and
the partial trace over the last strand. The integrals of the weight forms
of the representations by these elements satisfy the equation of the
pentagon. The partial trace of the equation writes the integral over the
interval as a coboundary, and the traces of the powers of the partial
trace are zero. Hence the integrals vanish on the four-pointed sphere. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

/-- The representations of the motions by elements of the tensor powers of a Hopf algebra. -/
structure Powers (r : ℕ) where
  B : ℕ → Type
  [ring : ∀ m, Ring (B m)]
  [algebra : ∀ m, Algebra ℂ (B m)]
  [finite : ∀ m, FiniteDimensional ℂ (B m)]
  rho : ∀ m, Twisted m r →* B m
  /-- Doubling a strand. -/
  double : ∀ m : ℕ, ℕ → (B m →ₐ[ℂ] B (m+1))
  /-- Adding a strand after the others. -/
  left : ∀ m, B m →ₐ[ℂ] B (m+1)
  /-- Adding a strand before the others. -/
  right : ∀ m, B m →ₐ[ℂ] B (m+1)
  double_rho : ∀ {m c : ℕ} (hc : c < m) (g : Twisted m r), double m c (rho m g) =
    rho (m+1) (outerHom r (t := m) (s := 2) (n := m+1) (a := c) (by omega) hc (by omega) g)
  left_rho : ∀ {m : ℕ} (g : Twisted m r), left m (rho m g) =
    rho (m+1) (innerHom r (t := 2) (s := m) (n := m+1) (a := 0) (by omega) (by omega) g)
  right_rho : ∀ {m : ℕ} (g : Twisted m r), right m (rho m g) =
    rho (m+1) (innerHom r (t := 2) (s := m) (n := m+1) (a := 1) (by omega) (by omega) g)
  /-- The diagonal elements. -/
  D : Type
  diag : ∀ m, D → B m
  diag_rho : ∀ (m : ℕ) (d : D) (g : Twisted m r), Commute (diag m d) (rho m g)
  single : ∀ {m a : ℕ} (_ : a < m) (x : B m), Commute (rho m (geo r m a (a+1))) x
  total : ∀ {m : ℕ} (_ : 1 ≤ m) (x : B m), (∀ d, Commute (diag m d) x) →
    Commute (rho m (geo r m 0 m)) x
  left_diag : ∀ {m : ℕ} (x : B m), (∀ d, Commute (diag m d) x) →
    ∀ d, Commute (diag (m+1) d) (left m x)
  left_double : ∀ (x : B 2), (∀ d, Commute (diag 2 d) x) →
    ∀ y, Commute (left 2 x) (double 2 0 y)
  /-- The partial trace over the last strand. -/
  last : ∀ m, B (m+1) →ₗ[ℂ] B m
  last_left : ∀ {m : ℕ} (x : B m), last m (left m x) = x
  last_right : ∀ {m : ℕ} (x : B (m+1)), last (m+1) (right (m+1) x) = right m (last m x)
  last_double : ∀ {m c : ℕ} (_ : c < m) (x : B (m+1)),
    last (m+1) (double (m+1) c x) = double m c (last m x)
  last_top : ∀ {m : ℕ} (x : B (m+1)), last (m+1) (double (m+1) m x) = left m (last m x)
  last_mul : ∀ {m : ℕ} (g : B m) (x : B (m+1)), last m (left m g*x) = g*last m x
  last_diag : ∀ {m : ℕ} (x : B (m+1)), (∀ d, Commute (diag (m+1) d) x) →
    ∀ d, Commute (diag m d) (last m x)
  trace : B 2 →ₗ[ℂ] ℂ
  trace_comm : ∀ x y : B 3, trace (last 2 (x*y)) = trace (last 2 (y*x))
  trace_idem : ∀ u : B 2, u*u = u → trace u = 0 → u = 0

attribute [instance] Powers.ring Powers.algebra Powers.finite

namespace TwistedSpheres
variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r) {t s n a : ℕ}

theorem outer_fixed (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) {g : Twisted t r} {x : M.X t}
    (hx : g • x = x) (y : M.X s) : outerHom r e ha hs g • M.glue e ha x y = M.glue e ha x y := by
  have := M.glue_act e ha hs g 1 x y
  rw [hx,one_smul] at this
  exact ((congrArg (fun k => k • M.glue e ha x y)
    (DFunLike.congr_fun (clutch_inl (r := r) e ha hs) g)).symm.trans this.symm)

theorem inner_fixed (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) (x : M.X t) {g : Twisted s r}
    {y : M.X s} (hy : g • y = y) : innerHom r e ha g • M.glue e ha x y = M.glue e ha x y := by
  have := M.glue_act e ha hs 1 g x y
  rw [hy,one_smul] at this
  exact ((congrArg (fun k => k • M.glue e ha x y)
    (DFunLike.congr_fun (clutch_inr (r := r) e ha hs) g)).symm.trans this.symm)

theorem point_fixed (g : Twisted 2 r) : g • M.point = M.point := M.single _
end TwistedSpheres

theorem outerCut_le {a s j : ℕ} (h : j ≤ a) : outerCut a s j = j := ite_eq_left h
theorem outerCut_gt {a s j : ℕ} (h : a < j) : outerCut a s j = j+(s-1) :=
  ite_eq_right (Nat.not_le.mpr h)

namespace Powers
variable {h : Theory} {r : ℕ} {M : TwistedSpheres h r} (W : Weights M) (P : Powers r)

/-- The integral of the weight form of the elements of the motions. -/
abbrev w {m : ℕ} (hm : 2 ≤ m) (x y : M.X m) : P.B m := W.val hm (P.rho m) x y

section Clutch
variable {m : ℕ} (hm : 2 ≤ m)

theorem w_double {c : ℕ} (hc : c < m) (x x' : M.X m) :
    P.w W (m := m+1) (by omega) (M.glue (s := 2) (a := c) (by omega) hc x M.point)
      (M.glue (s := 2) (a := c) (by omega) hc x' M.point) = P.double m c (P.w W hm x x') := by
  exact (W.val_left (t := m) (s := 2) (n := m+1) (by omega) hc hm le_rfl (by omega)
    (P.rho (m+1)) x x' M.point).symm.trans
    (W.val_map hm (P.rho m) (P.double m c) _ (fun g => (P.double_rho hc g).symm) x x')

theorem w_left (y y' : M.X m) :
    P.w W (m := m+1) (by omega) (M.glue (t := 2) (a := 0) (by omega) (by omega) M.point y)
      (M.glue (t := 2) (a := 0) (by omega) (by omega) M.point y') = P.left m (P.w W hm y y') := by
  exact (W.val_right (t := 2) (s := m) (n := m+1) (by omega) (by omega) le_rfl hm (by omega)
    (P.rho (m+1)) M.point y y').symm.trans
    (W.val_map hm (P.rho m) (P.left m) _ (fun g => (P.left_rho g).symm) y y')

theorem w_right (y y' : M.X m) :
    P.w W (m := m+1) (by omega) (M.glue (t := 2) (a := 1) (by omega) (by omega) M.point y)
      (M.glue (t := 2) (a := 1) (by omega) (by omega) M.point y') = P.right m (P.w W hm y y') := by
  exact (W.val_right (t := 2) (s := m) (n := m+1) (by omega) (by omega) le_rfl hm (by omega)
    (P.rho (m+1)) M.point y y').symm.trans
    (W.val_map hm (P.rho m) (P.right m) _ (fun g => (P.right_rho g).symm) y y')

theorem w_diag (x y : M.X m) (d : P.D) : Commute (P.diag m d) (P.w W hm x y) :=
  W.val_commute hm (P.rho m) (P.diag_rho m d) x y
end Clutch

section Motions
theorem commute_of_geo' {m : ℕ} {B : Type*} [Ring B] (ρ : Twisted m r →* B) (x : B)
    (hx : ∀ a b, a < b → b ≤ m → Commute (ρ (geo r m a b)) x) (g : Twisted m r) :
    Commute (ρ g) x := by
  have mem : g ∈ Subgroup.closure {x | ∃ a b, a < b ∧ b ≤ m ∧ x = geo r m a b} :=
    geo_generate (r := r) (m := m) ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem g hg => obtain ⟨a,b,hab,hb,rfl⟩ := hg; exact hx a b hab hb
  | one => rw [map_one]; exact Commute.one_left x
  | mul g k _ _ hg hk => rw [map_mul]; exact hg.mul_left hk
  | inv g _ hg =>
    have e : ρ g⁻¹*(ρ g*x)*ρ g⁻¹ = ρ g⁻¹*(x*ρ g)*ρ g⁻¹ := by rw [hg.eq]
    rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,mul_assoc,mul_assoc,← map_mul,
      mul_inv_cancel,map_one,mul_one] at e
    exact e.symm

/-- Two strands: the elements of the motions commute with the invariant elements. -/
theorem two_commute (x : P.B 2) (hx : ∀ d, Commute (P.diag 2 d) x) (g : Twisted 2 r) :
    Commute (P.rho 2 g) x := by
  refine commute_of_geo' (P.rho 2) x (fun a b hab hb => ?_) g
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by omega
  · exact P.single (by omega) x
  · exact P.single (by omega) x
  · exact P.total (by omega) x hx

theorem rho_double {m c : ℕ} (hc : c < m) {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    P.rho (m+1) (geo r (m+1) (outerCut c 2 i) (outerCut c 2 j)) =
      P.double m c (P.rho m (geo r m i j)) := by
  rw [P.double_rho hc,outer_geo _ _ _ hij hj]

theorem rho_left {m : ℕ} {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    P.rho (m+1) (geo r (m+1) (0+i) (0+j)) = P.left m (P.rho m (geo r m i j)) := by
  rw [P.left_rho,inner_geo _ _ hij hj]

theorem rho_right {m : ℕ} {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    P.rho (m+1) (geo r (m+1) (1+i) (1+j)) = P.right m (P.rho m (geo r m i j)) := by
  rw [P.right_rho,inner_geo _ _ hij hj]
end Motions

section Four
variable [NeZero r] (K : RealChambers M)

/-- The integral over the interval of the four-pointed sphere. -/
def e : P.B 3 := P.w W (by omega) (K.chamber 0) (K.chamber 1)

/-- The equation of the pentagon. -/
theorem pentagon : P.double 3 0 (P.e W K)+P.double 3 2 (P.e W K) =
    P.left 3 (P.e W K)+P.double 3 1 (P.e W K)+P.right 3 (P.e W K) := by
  let v := P.w W (M := M) (m := 4) (by omega)
  have ea : v (K.sideValue 0 0) (K.sideValue 0 1) = P.double 3 0 (P.e W K) :=
    P.w_double W (m := 3) (by omega) (by omega) (K.chamber 0) (K.chamber 1)
  have ab : v (K.sideValue 1 0) (K.sideValue 1 1) = P.double 3 1 (P.e W K) :=
    P.w_double W (m := 3) (by omega) (by omega) (K.chamber 0) (K.chamber 1)
  have bc : v (K.sideValue 2 0) (K.sideValue 2 1) = P.double 3 2 (P.e W K) :=
    P.w_double W (m := 3) (by omega) (by omega) (K.chamber 0) (K.chamber 1)
  have cd : v (K.sideValue 3 0) (K.sideValue 3 1) = P.left 3 (P.e W K) :=
    P.w_left W (m := 3) (by omega) (K.chamber 0) (K.chamber 1)
  have de : v (K.sideValue 4 0) (K.sideValue 4 1) = -P.right 3 (P.e W K) := by
    refine (P.w_right W (m := 3) (by omega) (K.rot (K.chamber 0)) (K.rot (K.chamber 1))).trans ?_
    rw [K.rot_zero,K.rot_one,← map_neg]
    exact congrArg _ (W.val_symm _ _ _ _)
  have add (x y z : M.X 4) : v x y+v y z = v x z := W.val_add _ _ x y z
  have symm (x y : M.X 4) : v y x = -v x y := W.val_symm _ _ x y
  rw [K.corner_ea_bc,K.corner_ea_cd] at ea
  rw [K.corner_ab_cd] at ab
  rw [← K.corner_ab_de,← K.corner_bc_de] at de
  have sum := add (K.sideValue 2 1) (K.sideValue 2 0) (K.sideValue 1 0)
  have sum' := add (K.sideValue 1 0) (K.sideValue 3 0) (K.sideValue 3 1)
  have sum'' := add (K.sideValue 2 1) (K.sideValue 1 0) (K.sideValue 3 1)
  rw [← sum,← sum',symm (K.sideValue 2 0) (K.sideValue 2 1),
    symm (K.sideValue 1 0) (K.sideValue 2 0),bc,de,ab,cd,ea,neg_neg] at sum''
  rw [← sum'']
  abel
/-- The partial trace of the integral. -/
def f : P.B 2 := P.last 2 (P.e W K)

/-- The part of the coboundary at the end where the first two strands meet. -/
def bottom : P.B 3 := P.left 2 (P.f W K)+P.double 2 0 (P.f W K)

/-- The part of the coboundary at the end where the last two strands meet. -/
def top : P.B 3 := P.right 2 (P.f W K)+P.double 2 1 (P.f W K)

theorem e_eq : P.e W K = P.bottom W K-P.top W K := by
  have := congrArg (P.last 3) (P.pentagon W K)
  rw [map_add,map_add,map_add,P.last_double (by omega : 0 < 2),P.last_top,P.last_left,
    P.last_double (by omega : 1 < 2),P.last_right] at this
  change P.double 2 0 (P.f W K)+P.left 2 (P.f W K) =
    P.e W K+P.double 2 1 (P.f W K)+P.right 2 (P.f W K) at this
  rw [bottom,top,add_comm (P.left 2 _),this]
  abel

theorem f_diag (d : P.D) : Commute (P.diag 2 d) (P.f W K) :=
  P.last_diag _ (P.w_diag W _ _ _) d

/-- The integrals from the end of the interval are a coboundary. -/
theorem coboundary (g : Twisted 3 r) : P.w W (by omega) (K.chamber 1) (g • K.chamber 1) =
    P.rho 3 g*P.bottom W K*P.rho 3 g⁻¹-P.bottom W K := by
  have fd := P.f_diag W K
  -- a generator which fixes the end where the first two strands meet
  have low (g : Twisted 3 r) (h₁ : g • K.chamber 1 = K.chamber 1)
      (h₂ : Commute (P.rho 3 g) (P.bottom W K)) : P.w W (by omega) (K.chamber 1) (g • K.chamber 1) =
      P.rho 3 g*P.bottom W K*P.rho 3 g⁻¹-P.bottom W K := by
    rw [h₁,h₂.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,sub_self]
    exact W.val_self _ _ _
  -- a generator which fixes the other end
  have high (g : Twisted 3 r) (h₁ : g • K.chamber 0 = K.chamber 0)
      (h₂ : Commute (P.rho 3 g) (P.top W K)) : P.w W (by omega) (K.chamber 1) (g • K.chamber 1) =
      P.rho 3 g*P.bottom W K*P.rho 3 g⁻¹-P.bottom W K := by
    have q : P.rho 3 g*P.top W K*P.rho 3 g⁻¹ = P.top W K := by
      rw [h₂.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    have s₁ := W.val_add (by omega) (P.rho 3) (K.chamber 1) (K.chamber 0) (g • K.chamber 1)
    have s₂ := W.val_act (by omega) (P.rho 3) g (K.chamber 0) (K.chamber 1)
    rw [h₁] at s₂
    rw [s₂,W.val_symm _ _ (K.chamber 0) (K.chamber 1)] at s₁
    refine s₁.symm.trans ?_
    change -P.e W K+P.rho 3 g*P.e W K*P.rho 3 g⁻¹ = _
    rw [P.e_eq W K,mul_sub,sub_mul,q]
    abel
  have mem : g ∈ Subgroup.closure {x | ∃ a b, a < b ∧ b ≤ 3 ∧ x = geo r 3 a b} :=
    geo_generate (r := r) (m := 3) ▸ Subgroup.mem_top g
  induction mem using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a,b,hab,hb,rfl⟩ := hg
    have one := K.chamber_one
    have zero := K.chamber_zero
    have inner₁ (i j : ℕ) (hij : i < j) (hj : j ≤ 2) :
        geo r 3 (0+i) (0+j) • K.chamber 1 = K.chamber 1 := by
      rw [one,← inner_geo (t := 2) (s := 2) (n := 3) (a := 0) (by omega) (by omega) hij hj]
      exact M.inner_fixed _ _ (by omega) _ (M.point_fixed _)
    have outer₁ (i j : ℕ) (hij : i < j) (hj : j ≤ 2) :
        geo r 3 (outerCut 0 2 i) (outerCut 0 2 j) • K.chamber 1 = K.chamber 1 := by
      rw [one,← outer_geo (t := 2) (s := 2) (n := 3) (a := 0) (by omega) (by omega) (by omega) hij hj]
      exact M.outer_fixed _ _ (by omega) (M.point_fixed _) _
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 2) ∨
          (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3) := by omega
    · exact low _ (inner₁ 0 1 (by omega) (by omega)) (P.single (by omega) _)
    · exact low _ (inner₁ 1 2 (by omega) (by omega)) (P.single (by omega) _)
    · exact low _ (outer₁ 1 2 (by omega) (by omega)) (P.single (by omega) _)
    · refine low _ (inner₁ 0 2 (by omega) (by omega)) (Commute.add_right ?_ ?_)
      · rw [show geo r 3 0 2 = geo r 3 (0+0) (0+2) from rfl,P.rho_left (by omega) (by omega)]
        exact (P.two_commute _ fd _).map (P.left 2)
      · rw [show geo r 3 0 2 = geo r 3 (outerCut 0 2 0) (outerCut 0 2 1) from rfl,
          P.rho_double (m := 2) (by omega) (by omega) (by omega)]
        exact (P.two_commute _ fd _).map (P.double 2 0)
    · refine low _ (outer₁ 0 2 (by omega) (by omega)) (Commute.add_right ?_ ?_)
      · exact P.total (by omega) _ (P.left_diag _ fd)
      · rw [show geo r 3 0 3 = geo r 3 (outerCut 0 2 0) (outerCut 0 2 2) from rfl,
          P.rho_double (m := 2) (by omega) (by omega) (by omega)]
        exact (P.two_commute _ fd _).map (P.double 2 0)
    · refine high _ ?_ (Commute.add_right ?_ ?_)
      · rw [zero,show geo r 3 1 3 = geo r 3 (1+0) (1+2) from rfl,
          ← inner_geo (t := 2) (s := 2) (n := 3) (a := 1) (by omega) (by omega) (by omega) (by omega)]
        exact M.inner_fixed _ _ (by omega) _ (M.point_fixed _)
      · rw [show geo r 3 1 3 = geo r 3 (1+0) (1+2) from rfl,P.rho_right (by omega) (by omega)]
        exact (P.two_commute _ fd _).map (P.right 2)
      · rw [show geo r 3 1 3 = geo r 3 (outerCut 1 2 1) (outerCut 1 2 2) from rfl,
          P.rho_double (m := 2) (by omega) (by omega) (by omega)]
        exact (P.two_commute _ fd _).map (P.double 2 1)
  | one =>
    rw [one_smul,inv_one,map_one,one_mul,mul_one,sub_self]
    exact W.val_self _ _ _
  | mul g k _ _ hg hk =>
    have s₁ := W.val_add (by omega) (P.rho 3) (K.chamber 1) (g • K.chamber 1) ((g*k) • K.chamber 1)
    have s₂ := W.val_act (by omega) (P.rho 3) g (K.chamber 1) (k • K.chamber 1)
    rw [← mul_smul] at s₂
    refine s₁.symm.trans ?_
    rw [s₂]
    change P.w W _ _ _+P.rho 3 g*P.w W _ _ _*P.rho 3 g⁻¹ = _
    rw [hg,hk,mul_inv_rev,map_mul,map_mul,mul_sub,sub_mul]
    simp only [mul_assoc]
    abel
  | inv g _ hg =>
    have s₂ := W.val_act (by omega) (P.rho 3) g⁻¹ (g • K.chamber 1) (K.chamber 1)
    rw [inv_smul_smul,inv_inv,W.val_symm _ _ (K.chamber 1)] at s₂
    refine s₂.trans ?_
    change P.rho 3 g⁻¹*(-P.w W _ _ _)*P.rho 3 g = _
    rw [hg,inv_inv,neg_sub,mul_sub,sub_mul]
    congr 1
    rw [mul_assoc,mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,← mul_assoc,← map_mul,
      inv_mul_cancel,map_one,one_mul]

/-- The traces of the multiples of the partial trace vanish. -/
theorem trace_zero (g : P.B 2) (hg : g ∈ Algebra.adjoin ℂ {P.f W K}) : P.trace (g*P.f W K) = 0 := by
  have hf : Commute (P.f W K) g := by
    have : Algebra.adjoin ℂ {P.f W K} ≤ Subalgebra.centralizer ℂ {P.f W K} := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
    exact (Subalgebra.mem_centralizer_iff ℂ).mp (this hg) _ rfl
  have hd : ∀ d, Commute (P.diag 2 d) g := by
    intro d
    have : Algebra.adjoin ℂ {P.f W K} ≤ Subalgebra.centralizer ℂ {P.diag 2 d} := by
      rw [Algebra.adjoin_le_iff]
      rintro _ rfl
      exact (Subalgebra.mem_centralizer_iff ℂ).mpr fun x hx => by
        rw [Set.mem_singleton_iff.mp hx]
        exact P.f_diag W K d
    exact (Subalgebra.mem_centralizer_iff ℂ).mp (this hg) _ rfl
  have hz : Commute (P.left 2 g) (P.bottom W K) :=
    Commute.add_right (hf.symm.map (P.left 2)) (P.left_double g hd _)
  obtain ⟨N,hN⟩ := Hull.radical_nilpotent (P.rho 3)
  let φ : P.B 3 →ₗ[ℂ] ℂ := (P.trace.comp (P.last 2)).comp (LinearMap.mulLeft ℂ (P.left 2 g))
  have := Scaling.functional_zero (W.scaling (by omega) (P.rho 3) (K.chamber 1) (P.bottom W K)
    (P.coboundary W K)) hN φ (fun x => by
      change P.trace (P.last 2 (P.left 2 g*(P.bottom W K*x-x*P.bottom W K))) = 0
      rw [mul_sub,map_sub,map_sub,sub_eq_zero,← mul_assoc (P.left 2 g) x,P.trace_comm (P.left 2 g*x),
        ← mul_assoc,← mul_assoc,hz.eq]) (P.e W K) (W.val_radical _ _ _ _)
  change P.trace (P.last 2 (P.left 2 g*P.e W K)) = 0 at this
  rwa [P.last_mul] at this

theorem f_nilpotent : IsNilpotent (P.f W K) :=
  Scaling.nilpotent_of_functional P.trace P.trace_idem _ (P.trace_zero W K)

include W K in
theorem radical_three : Hull.radical (P.rho 3) = ⊥ := by
  obtain ⟨N,hN⟩ := Hull.radical_nilpotent (P.rho 3)
  refine Scaling.eq_bot (W.scaling (by omega) (P.rho 3) (K.chamber 1) (P.bottom W K)
    (P.coboundary W K)) (Hull.radical_mul _) hN ?_
  exact Commute.isNilpotent_add (P.left_double _ (P.f_diag W K) _)
    ((P.f_nilpotent W K).map (P.left 2)) ((P.f_nilpotent W K).map (P.double 2 0))

include K in
/-- The integrals vanish on the four-pointed sphere. -/
theorem three (x y : M.X 3) : P.w W (by omega) x y = 0 := by
  have := W.val_radical (by omega) (P.rho 3) x y
  rwa [P.radical_three W K,Submodule.mem_bot] at this
end Four
end Powers
end LeanK6.PeriodMaps.Harmonic
end
