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

public import LeanK6.Moduli.RootStacks.Equations.SewFocus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Focus

structure Pivot (p : Focus n m) (T : Tree m) (A : Distance n) (B : Distance m) : Prop where
  visible : p.Visible A
  same : ∀ {q : Curves m}, q ∈ T.locus → (Focus.project visible).Same B q

namespace Pivot

variable {T T' : Tree m} {p : Focus n m} {A A' : Distance n} {B B' : Distance m}
variable (u : Pivot p T A B) (v : Pivot p T' A' B')

def ratio : Formula (1 : Test T) :=
  Formula.ratio (Focus.project u.visible) B (fun q _ => (u.same q.curve_mem).le)

theorem ratio_complex (q : Coarse T ℂ) :
    u.ratio.val q isUnit_one = (Focus.project u.visible).quotientValue B q.curve :=
  Formula.ratio_complex _ _ _ _ _

def unit (q : Coarse T R) : Rˣ :=
  (u.ratio.unit (fun x _ => by
    rw [ratio_complex,isUnit_iff_ne_zero]; exact Distance.value_ne (u.same x.curve_mem)) q isUnit_one).unit

theorem unit_map (f : R →+* S) (q : Coarse T R) :
    Units.map f.toMonoidHom (u.unit q) = u.unit (q.push f) :=
  Units.ext (u.ratio.map f q isUnit_one)

variable [NeZero r] {z : Stable n r} {x y : Stable m r}

def root (x : Stable m r) : ℂ := (Focus.project u.visible).quotientRoot B x

theorem ne (h : x ∈ T.vicinity) : u.root x ≠ 0 :=
  (u.same (mem_locus.mpr h)).nonzero

theorem power (x : Stable m r) (q : Coarse T ℂ) (e : forget x = q.curve) :
    u.root x ^ r = (u.unit q : ℂ) := by
  rw [root,Distance.transport e (u.same q.curve_mem).le]
  exact (u.ratio_complex q).symm

theorem continuous (h : x ∈ T.vicinity) : ContinuousAt u.root x :=
  (u.same (mem_locus.mpr h)).le.continuous

theorem chain (a : p.Aligned z x) (b : x ∈ T.vicinity) (d : x ∈ T'.vicinity)
    (e : B.Inside B' (forget x)) :
    A.quotientRoot A' z * v.root x = u.root x * B.quotientRoot B' x := by
  have l := (u.same (mem_locus.mpr b)).le
  have t := v.same (mem_locus.mpr d)
  have c := (l.trans e).trans t.symm.le
  rw [a.ratio u.visible v.visible c,root,root,Distance.chain c t.le,Distance.chain l e]

omit [NeZero r] in
theorem phase_div (f g : Phase r) : (f / g).val.val = f.val.val / g.val.val :=
  Units.val_div_eq_div_val _ _

def ray (A A' : Distance m) (x : Stable m r) (g : Gauge m r) : ℂ :=
  A.quotientRoot A' x * (A'.factor g).val.val

theorem ray_ne {A A' : Distance m} {x : Stable m r} (e : A.Same A' (forget x)) (g : Gauge m r) :
    ray A A' x g ≠ 0 := mul_ne_zero e.nonzero (Units.ne_zero _)

theorem motion (a : p.Aligned z x) (b : x ∈ T.vicinity) (d : y ∈ T'.vicinity)
    (e : B.Inside B' (forget x)) {g : Gauge m r} {w : Gauge n r} {c : Phase r}
    (t : p.Balanced w g c) (s : rotate g y = x) :
    ray A A' z w * v.root y = c.val.val * u.root x * ray B B' x g := by
  have k := u.chain v a b (RootCurve.belongs d s) e
  have l : ((Focus.project v.visible).factor g).val.val * v.root y =
      v.root x * (B'.factor g).val.val := by
    have h := (v.same (mem_locus.mpr d)).le.rotate_root g
    rw [s] at h
    rw [root,root,h,phase_div,mul_right_comm,
      div_mul_cancel₀ _ (B'.factor g).val.ne_zero]
  rw [ray,ray,t v.visible]
  change _ * (c.val.val * ((Focus.project v.visible).factor g).val.val) * v.root y = _
  calc
    _ = c.val.val * ((A.quotientRoot A' z * v.root x) * (B'.factor g).val.val) := by
      rw [mul_assoc,mul_assoc c.val.val,l]; ring
    _ = _ := by rw [k]; ring

end Pivot

end Sew

end LeanK6.Divisibility.RootAlgebra
end
