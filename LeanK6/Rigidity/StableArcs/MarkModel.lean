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

public import LeanK6.Rigidity.StableArcs.MarkJet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.MonodromyArithmetic.StableArc
open RootAlgebra RootAlgebra.Ratios
open Moduli Moduli.Tree
open scoped Classical
open Finset

variable {m : ℕ} {i j k a b : Fin m} {R : Type} [CommRing R]


namespace Marked
variable (M : Marked m) (v : Option (Fin m) → ℂˣ)

def withVectors (Q : Coarse M.chart R) (u : Option (Fin m) → Rˣ) : Frame M.chart 1 R where
  base := Q
  coeff := Sum.elim u (fun _ => 1)
  sectionVal := Sum.elim (fun _ => 0) (fun _ => 1)
  power k := by
    rw [pow_one]
    rcases k with i|D
    · exact mul_zero _
    rw [Q.section_outside D (M.off D)]
    exact mul_one _
  mark _ := rfl

def normalized (z : Option (Fin m)) : ℂˣ :=
  (M.chartAt z).transport (M.chart_maps z) ((M.chartAt z).den_unit (M.chart_maps z)) (v z)

structure Model where
  frame : Frame M.chart 1 ℂ
  ratios : (Ratios.Data.coordinates frame.base).Rel M.ratios
  vectors : ∀ z, (M.chartAt z).Jets (M.evalAt (Ratios.Data.coordinates frame.base) z)
    (v z) (frame.coeff (.inl z))

def present : M.Model v where
  frame := M.withVectors M.fits.chart (M.normalized v)
  ratios := M.fits.represents
  vectors z := by
    rw [M.evalAt_eq (show (Ratios.Data.coordinates
      (M.withVectors M.fits.chart (M.normalized v)).base).Rel M.ratios from M.fits.represents)]
    exact (M.chartAt z).lift (M.chart_maps z) ((M.chartAt z).den_unit (M.chart_maps z)) (v z)

namespace Model
variable {M v} (Y : M.Model v)

def place (z : Option (Fin m)) : ℂ :=
  z.elim (M.point none) fun k =>
    let A := M.basis (some k)
    (M.gauge A).inverse ((Ratios.Data.coordinates Y.frame.base).read A.a k A.b)

theorem place_eq (z : Option (Fin m)) : Y.place z = M.point z := by
  rcases z with _|k
  · rfl
  · simp only [place,Option.elim_some,Y.ratios.read]
    exact Fractional.inverse_eq _ (M.gauge_maps _ _)

variable (i : Option (Fin m)) (l : ℕ) [Algebra ℂ R]

def coefficient (t : Rˣ) (z : Option (Fin m)) : Rˣ :=
  Units.map (algebraMap ℂ R).toMonoidHom (Y.frame.coeff (.inl z)) *
    if z = i then t ^ l else 1

def punctured (t : Rˣ) : Frame M.chart 1 R :=
  M.withVectors (Y.frame.base.push (algebraMap ℂ R)) (Y.coefficient i l t)

theorem maps {S : Type} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (t : Rˣ) :
    (Y.punctured i l t).push f.toRingHom =
      Y.punctured i l (Units.map f.toMonoidHom t) := by
  apply Frame.ext
  · apply Coarse.ext
    · exact funext (fun _ => f.commutes _)
    · exact funext (fun _ => f.commutes _)
  · funext k
    apply Units.ext
    rcases k with z|D
    · change f ((Y.coefficient i l t z) : R) =
        ((Y.coefficient i l (Units.map f.toMonoidHom t) z) : S)
      by_cases h : z = i <;> simp [coefficient,h]
    · exact map_one _
  · funext k
    rcases k with z|D
    · exact map_zero _
    · exact map_one _

theorem jets (t : ℂˣ) (z : Option (Fin m)) :
    (M.chartAt z).Jets (M.evalAt (Ratios.Data.coordinates Y.frame.base) z)
      (↑(v z) * if z = i then (t : ℂ) ^ l else 1) ((Y.punctured i l t).coeff (.inl z)) := by
  have h := (M.chartAt z).scale (Y.vectors z) (if z = i then (t : ℂ) ^ l else 1)
  by_cases e : z = i <;> simpa [punctured,withVectors,coefficient,e] using! h

end Model
end Marked

end LeanK6.Divisibility.MonodromyArithmetic.StableArc
end
