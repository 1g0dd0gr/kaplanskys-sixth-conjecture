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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.NodeOpen
public import LeanK6.Moduli.UniversalCurve.LocalCharts.FiberCharts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

variable (hm : 2 ≤ m) (h : d.Fits T)

def model : Slot T → AffineOpen R
  | .input i => AffineOpen.inputOpen d i (T.marking hm (some i))
  | .output => AffineOpen.outputOpen d (T.marking hm none)
  | .node N => AffineOpen.nodeOpen (Seam.ofTree h N)

variable (q : Slot T)

abbrev Coordinate := (model hm h q).Coordinate

theorem flat : Module.Flat R (Coordinate hm h q) :=
  (model hm h q).flat

theorem finite_presentation : Algebra.FinitePresentation R (Coordinate hm h q) :=
  (model hm h q).presented

def modelEquiv [Algebra R B] :
    ∀ q : Slot T, (Coordinate hm h q →ₐ[R] B) ≃ Plane hm (h.push (algebraMap R B)) q
  | .input i => AffineOpen.inputEquiv (input hm h i)
  | .output => AffineOpen.outputEquiv (output hm h)
  | .node N => AffineOpen.nodeEquiv (Seam.ofTree h N)

section

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {X Y Z : Site} {a : Data m X.unop}
variable (k : a.Fits T) (f : Y ⟶ X) (g : Z ⟶ Y)

abbrev Test :=
  let := f.unop.hom.toRingHom.toAlgebra
  Coordinate hm k q →ₐ[X.unop] Y.unop

def thenTest (w : Test hm q k f) : Test hm q k (g ≫ f) :=
  let := f.unop.hom.toRingHom.toAlgebra
  let := (g ≫ f).unop.hom.toRingHom.toAlgebra
  (show Y.unop →ₐ[X.unop] Z.unop from { __ := g.unop.hom.toRingHom, commutes' _ := rfl }).comp w

def algebraicChart : Test hm q k f ≃ Plane hm (k.push f.unop.hom.toRingHom) q :=
  let := f.unop.hom.toRingHom.toAlgebra
  modelEquiv hm k q

theorem algebraic_chart_natural (w : Test hm q k f) :
    algebraicChart hm q k (g ≫ f) (thenTest hm q k f g w) =
      push hm _ g.unop.hom.toRingHom q (algebraicChart hm q k f w) := by
  cases q with
  | input i => exact Subtype.ext rfl
  | output => exact Subtype.ext rfl
  | node N =>
    let := (g ≫ f).unop.hom.toRingHom.toAlgebra
    exact AffineOpen.chart_ext (Seam.ofTree k N) rfl rfl

def chartIso :
    Test hm q k f ≃ {u : AffineFiber (S:=Y) (imageOf a f) // InChart hm
      (k.push f.unop.hom.toRingHom) q u} :=
  (algebraicChart hm q k f).trans (chartEquiv hm _ _)

theorem chart_natural (w : Test hm q k f) :
    (chartIso hm q k (g ≫ f) (thenTest hm q k f g w)).val =
      transport g (chartIso hm q k f w).val := by
  change chart (X:=Z) hm (k.push (g ≫ f).unop.hom.toRingHom) q
      (algebraicChart hm q k (g ≫ f) (thenTest hm q k f g w)) =
    transport g (chart (X:=Y) hm (k.push f.unop.hom.toRingHom) q (algebraicChart hm q k f w))
  rw [algebraic_chart_natural,chart_restrict]
  rfl

end

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
