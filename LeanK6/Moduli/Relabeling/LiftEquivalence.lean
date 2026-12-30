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

public import LeanK6.Moduli.Relabeling.LiftFull
public import LeanK6.Moduli.Relabeling.LiftSection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 68000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

variable {S T U V : Site}

open Clutching.Framed
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

namespace Action
variable (F : Action m r)

variable {X Y : Section (roots m r) S}

def identify (i : X.domain ≤ Y.domain)
    (l : ∀ {T : Site} (f : T ⟶ S) (h : X.domain f), F.Link (X.obj f h) (Y.obj f (i _ h)))
    (n : ∀ {T U : Site} (f : T ⟶ S) (h : X.domain f) (g : U ⟶ T),
      F.Square (l f h) (l (g ≫ f) (X.domain.downward_closed h g)) g
        (X.change f h g) (Y.change f (i _ h) g)) :
    ((F.lift S).obj X).Hom Y where
  app {T} f h _ := (F.post (F.link X f h) (l f (F.input X f h))).choose
  natural {T U} f h _ g := by
    let k := ((F.lift S).obj X).domain.downward_closed h g
    have a := (F.post (F.link X f h) (l f (F.input X f h))).choose_spec.comp
      (n f (F.input X f h) g)
    have b := (F.link_change X f h g).comp
      (F.post (F.link X (g ≫ f) k) (l (g ≫ f) (F.input X _ k))).choose_spec
    erw [Atlas.map_id,Category.id_comp] at a
    erw [Atlas.unit,Atlas.unit,Category.comp_id] at b
    exact a.right b

variable (e : ∀ S : Site, (F.app S).IsEquivalence)

def identify_prior (Y : Section (roots m r) S) :
    (F.lift S).obj (F.priorSection e Y) ⟶ Y :=
  F.identify (X:=F.priorSection e Y) (Y:=Y)
    (fun {_} f h => F.member Y f h) (fun {_} f h => (F.prior Y f h).link) (F.prior_change e Y)

include e in
theorem lift_equivalence (S : Site) : (F.lift S).IsEquivalence where
  faithful := (F.lift_full e S).faithful
  full := (F.lift_full e S).full
  essSurj := ⟨fun Y => ⟨F.priorSection e Y,⟨asIso (F.identify_prior e Y)⟩⟩⟩

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

