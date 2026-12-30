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

public import LeanK6.Moduli.RootStacks.Equations.Realize
public import LeanK6.Moduli.RootStacks.Atlases.Atlas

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

variable {Y : Type*} [TopologicalSpace Y]

theorem Coarse.continuous_curve {f : Y → Coarse T ℂ}
    (hs : Continuous (fun y => (f y).shape)) (hn : Continuous (fun y => (f y).normal)) :
    Continuous (fun y => (f y).curve) := by
  have h : Continuous (fun y => (f y).chartData) := by
    refine hs.prodMk (continuous_pi fun V => ?_)
    exact ((continuous_apply _).comp hn).mul
      (((spot_continuous (T.parent V) (other V)).comp hs).sub
        ((spot_continuous (T.parent V) (first V.val)).comp hs))
  exact continuous_iff_continuousAt.mpr fun y =>
    (plumb_continuous (f y).chart_mem).comp (f := fun y => (f y).chartData) h.continuousAt

theorem Frame.continuous_curve {f : Y → Frame T r ℂ}
    (hs : Continuous (fun y => (f y).base.shape))
    (hc : ∀ k, Continuous (fun y => ((f y).coeff k : ℂ)))
    (ht : ∀ k, Continuous (fun y => (f y).sectionVal k)) :
    Continuous (fun y => (f y).curve) := by
  have hn : Continuous fun y => (f y).base.normal :=
    continuous_pi fun V =>
      ((hc (.inr (Tree.cut V))).mul ((ht (.inr (Tree.cut V))).pow r)).congr
        (fun y => ((f y).normal_eq V).symm)
  have hb := Coarse.continuous_curve (f := fun y => (f y).base) hs hn
  apply continuous_induced_rng.mpr
  exact (continuous_const (y := (show RootSpace.Label m from T))).prodMk
    (hb.prodMk ((continuous_pi hc).prodMk (continuous_pi ht)))

theorem Frame.continuous_encode {f : Y → Frame T r ℂ}
    (h : Continuous (fun y => (f y).curve)) :
    Continuous (fun y => Framing.encode (f y)) := by
  have hb : Continuous fun y => (f y).base.curve := RootSpace.continuous_base.comp h
  have hs : Continuous fun y => (f y).base.shape := by
    have ht : Continuous fun y => T.recover (f y).base.curve :=
      continuous_iff_continuousAt.mpr fun y =>
        (recover_continuous (f y).base.curve_mem).comp (f := fun y => (f y).base.curve) hb.continuousAt
    exact ht.fst.congr (fun y => congrArg Prod.fst (f y).base.curve_recover)
  refine continuous_pi ?_
  rintro ((s|V)|(j|D))
  · exact (continuous_apply s).comp hs
  · exact (RootSpace.continuous_section (.inr (Tree.cut V))).comp h
  · exact (RootSpace.continuous_coeff (.inl j)).comp h
  simp only [Framing.encode,Sum.elim_inr]
  split
  · exact (RootSpace.continuous_coeff (.inr D)).comp h
  · exact (RootSpace.continuous_section (.inr D)).comp h

variable [NeZero r]

theorem Frame.continuous_of_encode {f : Y → Frame T r ℂ}
    (h : Continuous (fun y => Framing.encode (f y))) :
    Continuous (fun y => (f y).curve) := by
  have ht : ∀ k, Continuous (fun y => (f y).sectionVal k) := by
    rintro (j|D)
    · exact continuous_const.congr (fun y => ((f y).mark j).symm)
    by_cases b : D.val ∈ T.vertices
    · exact (continuous_apply (.inl (.inr (D.strand b)))).comp h
    · simpa only [Function.comp_def,Framing.encode,Sum.elim_inr,ite_eq_right b] using
        ((continuous_apply (.inr (.inr D))).comp h)
  refine continuous_curve (continuous_pi fun s => (continuous_apply (.inl (.inl s) : FrameCoordinates T)).comp h) ?_ ht
  rintro (j|D)
  · exact (continuous_apply (.inr (.inl j))).comp h
  by_cases b : D.val ∈ T.vertices
  · simpa only [Function.comp_def,Framing.encode,Sum.elim_inr,ite_eq_left b] using
      ((continuous_apply (.inr (.inr D))).comp h)
  have ne (y : Y) := pow_ne_zero r ((f y).off_unit D b).ne_zero
  apply (((ht (.inr D)).pow r).inv₀ ne).congr
  intro y
  exact inv_eq_of_mul_eq_one_left ((f y).off_eq D b)

def framedComplex (T : Tree m) (r : ℕ) [NeZero r] : (framed T r).C ≃ₜ Sector T r where
  toEquiv := (framedPoints T r ℂ).trans (Frame.sectorEquiv T r)
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact Frame.continuous_of_encode (f := framedPoints T r ℂ)
      ((Principal.read_continuous (frameDenom T r)).congr (fun x => (read_framed x).symm))
  continuous_invFun := by
    apply Principal.continuous_of_read
    apply Frame.continuous_encode (f := (Frame.sectorEquiv T r).symm)
    exact continuous_subtypeVal.congr fun y => (Frame.curve_fromCurve y.val y.property).symm

end LeanK6.Divisibility.RootAlgebra
end
