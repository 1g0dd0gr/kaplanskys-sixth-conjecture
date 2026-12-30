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

public import LeanK6.LinkInvariants.RibbonTangles.Charting
public import LeanK6.LinkInvariants.RibbonTangles.Circuit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Signed bundles and their geometric intertwiners (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


/-- A direct sum of signed tensor words, possibly in transported coordinates.
The action and both orientations refer to the same finite coordinate space. -/
structure Signed (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J))) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  P : J →ₐ[K] Matrix V V K
  chart : Charting ρ T hs P

attribute [instance] Signed.fin Signed.dec

namespace Signed
variable {X Y Z W : Signed ρ T hs}

abbrev unit : Signed ρ T hs where
  V := Unit
  P := Rep.unit K J
  chart := Charting.unit

abbrev tensor (X Y : Signed ρ T hs) : Signed ρ T hs where
  V := X.V × Y.V
  P := Rep.pair X.P Y.P
  chart := X.chart.tensor Y.chart

abbrev dual (X : Signed ρ T hs) : Signed ρ T hs where
  V := X.V
  P := Rep.dual X.P
  chart := X.chart.dual

abbrev wire (X Y : Signed ρ T hs) : Signed ρ T hs := X.dual.tensor Y

structure Arrow (X Y : Signed ρ T hs) (F : Matrix Y.V X.V K) : Prop where
  hom : Rep.Hom X.P Y.P F
  diagram : X.chart.front.Map Y.chart.front F

namespace Arrow

theorem ident (X : Signed ρ T hs) : Arrow X X 1 :=
  ⟨Rep.identity X.P, Grid.Map.id X.chart.front⟩

theorem trans {F : Matrix Y.V X.V K} {G : Matrix Z.V Y.V K}
    (f : Arrow X Y F) (g : Arrow Y Z G) : Arrow X Z (G * F) :=
  ⟨Rep.comp _ _ _ f.hom g.hom, f.diagram.trans g.diagram⟩

theorem pair {F : Matrix Y.V X.V K} {G : Matrix W.V Z.V K}
    (f : Arrow X Y F) (g : Arrow Z W G) :
    Arrow (X.tensor Z) (Y.tensor W) (F ⊗ₖ G) :=
  ⟨Rep.tensor_map _ _ _ _ f.hom g.hom, f.diagram.prod g.diagram⟩

theorem assoc (X Y Z : Signed ρ T hs) :
    Arrow ((X.tensor Y).tensor Z) (X.tensor (Y.tensor Z))
      (Rep.shift K (Equiv.prodAssoc X.V Y.V Z.V)) :=
  ⟨Rep.assoc X.P Y.P Z.P, Grid.Map.assoc X.chart.front Y.chart.front Z.chart.front⟩

theorem assocInv (X Y Z : Signed ρ T hs) :
    Arrow (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z)
      (Rep.shift K (Equiv.prodAssoc X.V Y.V Z.V).symm) :=
  ⟨Rep.invert _ _ _ (Rep.assoc X.P Y.P Z.P), Grid.Map.assoc' X.chart.front Y.chart.front Z.chart.front⟩

theorem left (X : Signed ρ T hs) :
    Arrow (unit.tensor X) X (Rep.shift K (Equiv.punitProd X.V)) :=
  ⟨Rep.left X.P, Grid.Map.left X.chart.front⟩

theorem leftInv (X : Signed ρ T hs) :
    Arrow X (unit.tensor X) (Rep.shift K (Equiv.punitProd X.V).symm) :=
  ⟨Rep.invert _ _ _ (Rep.left X.P), Grid.Map.left' X.chart.front⟩

theorem right (X : Signed ρ T hs) :
    Arrow (X.tensor unit) X (Rep.shift K (Equiv.prodPUnit X.V)) :=
  ⟨Rep.right X.P, Grid.Map.right X.chart.front⟩

theorem rightInv (X : Signed ρ T hs) :
    Arrow X (X.tensor unit) (Rep.shift K (Equiv.prodPUnit X.V).symm) :=
  ⟨Rep.invert _ _ _ (Rep.right X.P), Grid.Map.right' X.chart.front⟩

theorem cross (X Y : Signed ρ T hs) :
    Arrow (X.tensor Y) (Y.tensor X) (Rep.crossing X.P Y.P T) :=
  ⟨Rep.crosses T X.P Y.P, (X.chart.cross Y.chart).over⟩

end Arrow

theorem meridian (X : Signed ρ T hs) (a : Fin n) :
    X.chart.front.Map X.chart.front (X.P (T.drinfeld (character ρ a))) := by
  let B : Charting ρ T hs (Code.simple ρ a) := Charting.atom a
  have h := B.cross X.chart
  rw [← Rep.close_meridian T X.P ρ a (Code.simple ρ a) (fun _ => rfl)]
  exact (h.over.trans h.over').closeL B.duality

end Signed

/-- The distinguished columns form a basis of the invariant subspace.
The rows project onto the same subspace. In particular their sum of
outer products is the full projector even if there are no invariants. -/
structure Cable (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
    (L : Integral K J) (m : ℕ) where
  X : Signed ρ T hs
  col : Fin m → Matrix X.V Unit K
  row : Fin m → Matrix Unit X.V K
  vertex : ∀ i, Rep.Hom (Rep.unit K J) X.P (col i)
  covector : ∀ i, Rep.Hom X.P (Rep.unit K J) (row i)
  delta : ∀ i j, (row i * col j) () () = if i = j then 1 else 0
  project : ∑ i, col i * row i = X.P L.e

end LeanK6.Ribbon
