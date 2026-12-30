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

public import LeanK6.Moduli.RootStacks.Equations.Finite
public import LeanK6.Moduli.RootStacks.Equations.Sieve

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
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Gather

variable {X Y Z : Affine}

def compose (f : Regular X Y) (g : Regular Y Z) : Regular X Z :=
  Regular.ofCoord (f.pullCoord.comp g.pullCoord)

theorem compose_app (f : Regular X Y) (g : Regular Y Z) (x : X.Pt R) :
    (compose f g).app x = g.app (f.app x) := by
  apply (algebraPoints _ _).injective
  change Affine.evaluate _ = Affine.evaluate _
  rw [← Regular.evaluate_pullCoord,← g.evaluate_pullCoord,← f.evaluate_pullCoord,
    compose,Regular.pullCoord_ofCoord]
  rfl

theorem compose_etale (f : Regular X Y) (g : Regular Y Z) (hf : f.pullCoord.toRingHom.Etale)
    (hg : g.pullCoord.toRingHom.Etale) : (compose f g).pullCoord.toRingHom.Etale := by
  rw [compose,Regular.pullCoord_ofCoord]
  exact RingHom.Etale.stableUnderComposition _ _ hg hf

end Gather

namespace Bundle

abbrev Object (r : ℕ) (i : TreeIndex m) : Affine := chart (tree i) r

abbrev objects (m r : ℕ) : Affine := Gather.space (Object (m := m) r)

abbrev objIn (r : ℕ) (i : TreeIndex m) : Regular (Object r i) (objects m r) :=
  Gather.inc (Object r) i

variable [Fact (2 ≤ m)] [NeZero r]

abbrev Pair (r : ℕ) [NeZero r] (p : TreeIndex m × TreeIndex m) : Affine :=
  arrowChart (tree p.1) (tree p.2) r

abbrev arrows (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Affine := Gather.space (Pair (m := m) r)

abbrev arrowIn (r : ℕ) [NeZero r] (i j : TreeIndex m) :
    Regular (Pair r (i,j)) (arrows m r) := Gather.inc (Pair r) (i,j)

def source (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Regular (arrows m r) (objects m r) :=
  Gather.merge (Pair r) fun p =>
    Gather.compose (RootAlgebra.source (tree p.1) (tree p.2) r) (objIn r p.1)

def target (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] : Regular (arrows m r) (objects m r) :=
  Gather.merge (Pair r) fun p =>
    Gather.compose (RootAlgebra.target (tree p.1) (tree p.2) r) (objIn r p.2)

theorem source_in (i j : TreeIndex m) (a : (Pair r (i,j)).Pt R) :
    (source m r).app ((arrowIn r i j).app a) =
      (objIn r i).app ((RootAlgebra.source (tree i) (tree j) r).app a) := by
  rw [source,arrowIn,Gather.merge_app,Gather.compose_app]

theorem target_in (i j : TreeIndex m) (a : (Pair r (i,j)).Pt R) :
    (target m r).app ((arrowIn r i j).app a) =
      (objIn r j).app ((RootAlgebra.target (tree i) (tree j) r).app a) := by
  rw [target,arrowIn,Gather.merge_app,Gather.compose_app]

theorem source_etale (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (source m r).pullCoord.toRingHom.Etale := by
  unfold source
  apply Gather.merge_etale
  exact fun p => Gather.compose_etale _ _ (RootAlgebra.source_etale _ _ _) (Gather.inc_etale _ _)

theorem target_etale (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (target m r).pullCoord.toRingHom.Etale := by
  unfold target
  apply Gather.merge_etale
  exact fun p => Gather.compose_etale _ _ (RootAlgebra.target_etale _ _ _) (Gather.inc_etale _ _)

end Bundle

end LeanK6.Divisibility.RootAlgebra
end
