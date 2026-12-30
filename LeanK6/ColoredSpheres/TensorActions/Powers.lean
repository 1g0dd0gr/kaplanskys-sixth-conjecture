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

public import LeanK6.ColoredSpheres.TensorActions.Motions
public import LeanK6.ColoredSpheres.TensorActions.Regular
public import LeanK6.ColoredSpheres.Cabling.Induct

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.1. The tensor powers of a Hopf algebra with a crossing whose twist
has finite order satisfy the relations used in the rigidity argument. -/
noncomputable section
namespace LeanK6.PeriodMaps.Tensor
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open TensorProduct Coalgebra HopfAlgebra

theorem motions_ext {m r : ℕ} {G : Type*} [Monoid G] {f g : Twisted m r →* G}
    (h : ∀ a b, a < b → b ≤ m → f (geo r m a b) = g (geo r m a b)) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense geo_generate
  rintro _ ⟨a,b,hab,hb,rfl⟩
  exact h a b hab hb

variable {D : Type} [Ring D] [HopfAlgebra ℂ D] [Module.Finite ℂ D] (T : Crossing ℂ D)
  (hs : Function.Involutive (antipode ℂ (A := D))) {r : ℕ} (hr : T.curl^r = 1)

theorem double_rho {m c : ℕ} (hc : c < m) (g : Twisted m r) :
    double m c (rho T hs hr m g) = rho T hs hr (m+1)
      (outerHom r (t := m) (s := 2) (n := m+1) (a := c) (by omega) hc (by omega) g) := by
  refine DFunLike.congr_fun (f := ((double m c : Pow ℂ D m →ₐ[ℂ] Pow ℂ D (m+1)) :
    Pow ℂ D m →* Pow ℂ D (m+1)).comp (rho T hs hr m)) (g := (rho T hs hr (m+1)).comp (outerHom r
      (t := m) (s := 2) (n := m+1) (a := c) (by omega) hc (by omega))) (motions_ext ?_) g
  intro a b hab hb
  change double m c (rho T hs hr m (geo r m a b)) = rho T hs hr (m+1) (outerHom r _ _ _ (geo r m a b))
  rw [outer_geo _ _ _ hab hb,rho_geo T hs hr hab hb,bit_double _ hc hab hb]
  refine (rho_geo T hs hr ?_ ?_).symm
  · unfold cut; split <;> split <;> omega
  · unfold cut; split <;> omega

theorem left_rho {m : ℕ} (g : Twisted m r) : left m (rho T hs hr m g) = rho T hs hr (m+1)
    (innerHom r (t := 2) (s := m) (n := m+1) (a := 0) (by omega) (by omega) g) := by
  refine DFunLike.congr_fun (f := ((left m : Pow ℂ D m →ₐ[ℂ] Pow ℂ D (m+1)) :
    Pow ℂ D m →* Pow ℂ D (m+1)).comp (rho T hs hr m)) (g := (rho T hs hr (m+1)).comp (innerHom r
      (t := 2) (s := m) (n := m+1) (a := 0) (by omega) (by omega))) (motions_ext ?_) g
  intro a b hab hb
  change left m (rho T hs hr m (geo r m a b)) = rho T hs hr (m+1) (innerHom r _ _ (geo r m a b))
  rw [inner_geo _ _ hab hb,rho_geo T hs hr hab hb,bit_left _ hab hb,Nat.zero_add,Nat.zero_add,
    rho_geo T hs hr hab (by omega)]

theorem right_rho {m : ℕ} (g : Twisted m r) : right m (rho T hs hr m g) = rho T hs hr (m+1)
    (innerHom r (t := 2) (s := m) (n := m+1) (a := 1) (by omega) (by omega) g) := by
  refine DFunLike.congr_fun (f := ((right m : Pow ℂ D m →ₐ[ℂ] Pow ℂ D (m+1)) :
    Pow ℂ D m →* Pow ℂ D (m+1)).comp (rho T hs hr m)) (g := (rho T hs hr (m+1)).comp (innerHom r
      (t := 2) (s := m) (n := m+1) (a := 1) (by omega) (by omega))) (motions_ext ?_) g
  intro a b hab hb
  change right m (rho T hs hr m (geo r m a b)) = rho T hs hr (m+1) (innerHom r _ _ (geo r m a b))
  rw [inner_geo _ _ hab hb,rho_geo T hs hr hab hb,bit_right,Nat.add_comm 1 a,Nat.add_comm 1 b,
    rho_geo T hs hr (by omega) (by omega)]

theorem rho_invariant {m : ℕ} (g : Twisted m r) : Invariant (rho T hs hr m g) := by
  intro d
  refine (Harmonic.Powers.commute_of_geo' (rho T hs hr m) (diag m d) (fun a b hab hb => ?_) g).symm
  rw [rho_geo T hs hr hab hb]
  exact (bit_invariant (T.twist_commute hs) hab hb d).symm

/-- §4.1. The tensor powers of a Hopf algebra. -/
def powers : Harmonic.Powers r where
  B m := Pow ℂ D m
  rho := rho T hs hr
  double := double
  left := left
  right := right
  double_rho hc g := double_rho T hs hr hc g
  left_rho g := left_rho T hs hr g
  right_rho g := right_rho T hs hr g
  D := D
  diag m d := diag m d
  diag_rho m d g := rho_invariant T hs hr g d
  single ha x := by
    rw [rho_geo T hs hr (Nat.lt_succ_self _) ha]
    exact bit_single (T.twist_commute hs) ha x
  total hm x hx := by
    rw [rho_geo T hs hr hm le_rfl]
    exact hx T.twist
  left_diag x hx := Invariant.left hx
  left_double x hx y := Invariant.left_double hx y
  last := last (haar ℂ D)
  last_left x := last_left (haar_spec hs) x
  last_right x := last_right (haar ℂ D) x
  last_double hc x := last_double hc x
  last_top x := last_top (haar_spec hs) x
  last_mul g x := last_mul g x
  last_diag x hx := Invariant.last (haar_spec hs) hs hx
  trace := full (haar ℂ D) 2
  trace_comm x y := by rw [last_full,last_full,full_comm (haar_spec hs)]
  trace_idem u hu h := full_idempotent u hu h

end LeanK6.PeriodMaps.Tensor
end
