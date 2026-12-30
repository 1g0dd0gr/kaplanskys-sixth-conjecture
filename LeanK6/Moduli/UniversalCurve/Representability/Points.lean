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

public import LeanK6.Moduli.UniversalCurve.Representability.Erase
public import LeanK6.Moduli.RootStacks.Fibers.Tangent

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

variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data
variable {d e : Data m R}

theorem Rel.erase {x y : Data (m+1) R} (h : x.Rel y) : x.erase.Rel y.erase :=
  ((rel_iff x y).mp h).1

theorem Rel.extra {x y : Data (m+1) R} (h : x.Rel y) : x.extra.Match y.extra :=
  ((rel_iff x y).mp h).2

namespace Moving

variable {p : Moving d} {q : Moving e}

theorem augment_iff : p.augment.Rel q.augment ↔ d.Rel e ∧ p.Match q := by
  rw [rel_iff]
  exact and_congr_right fun _ => ⟨fun h => p.extra_match.symm.trans (h.trans q.extra_match),
    fun h => p.extra_match.trans (h.trans q.extra_match.symm)⟩

theorem augment_push (p : Moving d) (f : R →+* S) :
    (p.augment.push f).Rel (p.push f).augment :=
  (rel_iff _ _).mpr ⟨.refl _,(p.extra_match.push f).trans (p.push f).extra_match.symm⟩

theorem augment_base (f : R →+* S) {z : Moving (d.push f)} (h : (p.push f).Same z) :
    (p.augment.push f).Rel z.augment :=
  (p.augment_push f).trans (augment_iff.mpr ⟨.refl _,h⟩)

theorem Match.mark (h : d.Rel e) (l : Option (Fin m)) :
    (marked d l).Match (marked e l) := by
  intro i j _
  cases l with
  | none => rfl
  | some k => exact h i k j

def fromExtra (x : Data (m+1) R) (h : x.erase.Rel d) : Moving d := x.extra.rebase h

theorem fromExtra_augment (x : Data (m+1) R) (h : x.erase.Rel d) :
    (fromExtra x h).augment.Rel x :=
  (rel_iff _ _).mpr ⟨h.symm,(extra_match _).trans (rebase_match _ _)⟩

theorem extra_augment (x : Data (m+1) R) : x.extra.augment.Rel x :=
  (rel_iff _ _).mpr ⟨.refl _,extra_match _⟩

theorem same_iff_augment {q : Moving d} : p.Same q ↔ p.augment.Rel q.augment :=
  ⟨fun h => augment_iff.mpr ⟨.refl _,h⟩,fun h => (augment_iff.mp h).2⟩

end Moving
end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
