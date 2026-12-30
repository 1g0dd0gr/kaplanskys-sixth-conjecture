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

public import LeanK6.Moduli.RootStacks.Equations.Framed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

namespace Coarse

def chartData (q : Coarse T ℂ) : T.Data := (q.shape, lengths q.shape q.normal)

theorem chart_mem (q : Coarse T ℂ) : q.chartData ∈ T.region :=
  (discriminant_complex _ _).mp q.admissible

def curve (q : Coarse T ℂ) : Curves m := T.plumb q.chartData

theorem curve_mem (q : Coarse T ℂ) : q.curve ∈ T.locus :=
  T.patch.map_target q.chart_mem

theorem curve_recover (q : Coarse T ℂ) : T.recover q.curve = q.chartData :=
  T.patch.right_inv q.chart_mem

theorem curve_normal (q : Coarse T ℂ) (V : T.Node) :
    T.normals q.curve V = q.normal V := by
  rw [curve,normal_formula q.chart_mem]
  exact mul_div_cancel_right₀ _ (gap_ne q.chart_mem V)

theorem curve_section (q : Coarse T ℂ) (k : Index m) :
    Moduli.sectionAt T q.curve k = q.sectionAt k := by
  rcases k with i|D
  · rfl
  simp only [Moduli.sectionAt,sectionAt,Sum.elim_inr,Cut.parameter]
  split
  next b => exact q.curve_normal (D.strand b)
  next => rfl

theorem lengths_recover {q : Curves m} (h : q ∈ T.locus) :
    lengths (T.recover q).1 (T.normals q) = (T.recover q).2 := by
  funext V
  have w : T.plumb (T.recover q) = q := T.patch.left_inv h
  rw [lengths,← w,normal_formula (recover_mem h),w]
  exact div_mul_cancel₀ _ (gap_ne (recover_mem h) V)

def fromCurve (q : Curves m) (h : q ∈ T.locus) : Coarse T ℂ where
  shape := (T.recover q).1
  normal := T.normals q
  admissible := by
    rw [denominator,lengths_recover h,discriminant_complex]
    exact recover_mem h

theorem fromCurve_curve (q : Coarse T ℂ) : fromCurve q.curve q.curve_mem = q := by
  apply ext
  · change (T.recover q.curve).1 = _
    rw [q.curve_recover]
    rfl
  · exact funext q.curve_normal

theorem curve_fromCurve (q : Curves m) (h : q ∈ T.locus) : (fromCurve q h).curve = q := by
  change T.plumb ((T.recover q).1,lengths (T.recover q).1 (T.normals q)) = q
  rw [lengths_recover h]
  exact T.patch.left_inv h

def locusEquiv (T : Tree m) : Coarse T ℂ ≃ T.locus where
  toFun q := ⟨q.curve,q.curve_mem⟩
  invFun q := fromCurve q.val q.property
  left_inv := fromCurve_curve
  right_inv q := Subtype.ext (curve_fromCurve q.val q.property)

theorem curve_injective : Function.Injective (curve (T := T)) :=
  fun _ _ e => (locusEquiv T).injective (Subtype.ext e)

end Coarse

abbrev Sector (T : Tree m) (r : ℕ) := {x : RootCurve m r // x.tree = T}

namespace Frame

def curve (x : Frame T r ℂ) : RootCurve m r where
  tree := T
  base := x.base.curve
  mem := x.base.curve_mem
  coeff := x.coeff
  sectionVal := x.sectionVal
  power k := by rw [x.power,Coarse.curve_section]

def fromCurve (x : RootCurve m r) (e : x.tree = T) : Frame T r ℂ where
  base := Coarse.fromCurve x.base (e ▸ x.mem)
  coeff := x.coeff
  sectionVal := x.sectionVal
  power k := by
    rw [x.power,← Coarse.curve_section,Coarse.curve_fromCurve,e]
  mark i := by
    have z : (x.coeff (.inl i) : ℂ) * x.sectionVal (.inl i) ^ r = 0 := x.power _
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp z).resolve_left (Units.ne_zero _))

theorem fromCurve_curve (x : Frame T r ℂ) : fromCurve x.curve rfl = x :=
  ext (Coarse.fromCurve_curve x.base) rfl rfl

theorem curve_fromCurve (x : RootCurve m r) (e : x.tree = T) : (fromCurve x e).curve = x := by
  obtain ⟨U,q,h,c,u,d⟩ := x
  change U = T at e
  subst U
  unfold curve fromCurve
  dsimp only
  congr
  exact Coarse.curve_fromCurve q h

def sectorEquiv (T : Tree m) (r : ℕ) : Frame T r ℂ ≃ Sector T r where
  toFun x := ⟨x.curve,rfl⟩
  invFun y := fromCurve y.val y.property
  left_inv := fromCurve_curve
  right_inv y := Subtype.ext (curve_fromCurve y.val y.property)

end Frame

end LeanK6.Divisibility.RootAlgebra
end
