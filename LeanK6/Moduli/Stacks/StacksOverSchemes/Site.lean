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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.StackOnSite
public import Mathlib.RingTheory.RingHom.Etale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

def JointlyEtale {S : Site} (R : Sieve S) : Prop :=
  ∀ p : Ideal S.unop, p.IsPrime → ∃ (T : Site) (f : T ⟶ S),
    R f ∧ RingHom.Etale f.unop.hom.toRingHom ∧
      ∃ q : Ideal T.unop, q.IsPrime ∧ q.comap f.unop.hom.toRingHom = p

def ContainsEtale (J : GrothendieckTopology Site) : Prop :=
  ∀ (S : Site) (R : Sieve S), JointlyEtale R → R ∈ J S

def etaleTopology : GrothendieckTopology Site :=
  sInf {J | ContainsEtale J}

theorem covers_etale : ContainsEtale etaleTopology :=
  fun _ R h => (GrothendieckTopology.mem_sInf _ R).mpr fun _ hJ => hJ _ _ h

theorem etale_le_iff (J : GrothendieckTopology Site) :
    etaleTopology ≤ J ↔ ContainsEtale J :=
  ⟨fun h S R t => h S (covers_etale S R t),fun h => sInf_le h⟩

end LeanK6.Divisibility.Algebraic.Fibered
end
