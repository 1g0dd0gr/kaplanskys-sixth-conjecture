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

public import LeanK6.Moduli.RootStacks.Equations.BasicOpen
public import LeanK6.Moduli.RootStacks.Equations.AdjoiningRoots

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

variable {U : Tree m} [Fact (2 ≤ m)]

namespace Slice.Restriction

variable (B : Restriction T U r)

def labels (i : Port U) : B.Aˣ :=
  B.point.base.link Fact.out B.meets (port U i)

theorem labels_push (f : B.A →ₐ[ℂ] R) (x : Slice T r R) (e : B.point.push f.toRingHom = x)
    (o : x.base.Meets U) (i : Port U) :
    f (labels B i) = (x.base.link Fact.out o (port U i) : R) := by
  subst x
  refine (congrArg Units.val
    (B.point.base.link_map Fact.out f.toRingHom B.meets (port U i))).trans ?_
  congr 2
  exact (base_push _ _).symm

abbrev Extension (B : Restriction T U r) := AdjoiningRoots.Extension r (labels B)

variable (E : Extension B)

def choices : Choices (B.point.push E.ι.toRingHom) U where
  meets := by rw [base_push]; exact Coarse.meets_map _ B.meets
  root := E.root
  power i := Units.ext ((E.power i).trans (labels_push B E.ι _ rfl _ i))

variable [NeZero r]

def universalArrow : ArrowPoint T U r E.A := ArrowPoint.ofChoices (choices B E)

theorem universal_source :
    (universalArrow B E).source = B.point.push E.ι.toRingHom := rfl

theorem universal_root (i : Port U) :
    (universalArrow B E).root i = E.root i := ArrowPoint.ofChoices_root (choices B E) i

theorem source_ring :
    (universalArrow B E).source.eval = E.ι.comp B.ι := by
  rw [universal_source,eval_push,coord]

theorem source_etale : (universalArrow B E).source.eval.toRingHom.Etale := by
  rw [source_ring]
  exact RingHom.Etale.stableUnderComposition _ _ (BasicOpen.etale B) E.etale

theorem universal_surj (a : ArrowPoint T U r R) :
    ∃ f : E.A →ₐ[ℂ] R, ArrowPoint.push f (universalArrow B E) = a := by
  obtain ⟨g,e⟩ := B.represent a.arrow.base.meets
  have h (i : Port U) : (a.root i : R) ^ r = g (labels B i) :=
    (a.power i).trans (labels_push B g a.source e _ i).symm
  obtain ⟨f,d,p⟩ := E.lift g a.root h
  refine ⟨f,ArrowPoint.ext ?_ ?_⟩
  · change B.point.push (f.comp E.ι).toRingHom = a.source
    rw [d,e]
  · intro i
    rw [ArrowPoint.root_push,universal_root,p]

theorem universal_inj {f g : E.A →ₐ[ℂ] R}
    (h : ArrowPoint.push f (universalArrow B E) = ArrowPoint.push g (universalArrow B E)) :
    f = g := by
  apply E.unique
  · apply Restriction.unique B
    exact congrArg ArrowPoint.source h
  · intro i
    rw [← universal_root B E,← ArrowPoint.root_push,← ArrowPoint.root_push,h]

def homEquiv (R : Type) [CommRing R] [Algebra ℂ R] :
    (E.A →ₐ[ℂ] R) ≃ ArrowPoint T U r R :=
  Equiv.ofBijective (fun f => ArrowPoint.push f (universalArrow B E))
    ⟨fun _ _ => universal_inj B E,universal_surj B E⟩

end Slice.Restriction

end LeanK6.Divisibility.RootAlgebra
end
