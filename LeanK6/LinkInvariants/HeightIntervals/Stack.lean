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

public import LeanK6.LinkInvariants.HeightIntervals.Gauge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable {R' : V → ℤ}

theorem lifted_cross {p} (h : Swaps σ y color R s r p)
    (q : BySwaps (Switch D R) s r) (A : V → ℤ) :
    ∃ B : Diagram (port σ y color D s) (port σ y color D r),
      Matches B.full (crossTo A p) ∧ ∀ d, ∃ p',
      Swaps σ y color R (Layering.restrict D (only d) s) (Layering.restrict D (only d) r) p' ∧
        Matches (B.atDepth d) (crossTo A p') := by
  obtain ⟨B,hB,hh⟩ := switches_layered h q
  refine ⟨.stack B (gauged σ y color A D r),hB.stack (full_gauge _ _ _ _ _ _),?_⟩
  intro d
  obtain ⟨p',hp',u⟩ := hh d
  exact ⟨_,hp',u.stack (eval_gauge _ _ _ _ _ _ (only d))⟩

abbrev Parts (σ : Equiv.Perm V) (y : V → ℝ) (color : V → C) (K L A D R R' : V → ℤ)
    (es fs : List (Event V)) (s r s' r' : List V) (d : ℤ) : Prop :=
  let cut := Layering.restrict D (only d)
  let keep := fun es => script (restrictEvents D (only d) es)
  ∀ {p q a b}, Picture σ y color K (keep es) (cut s) (cut r) p →
    Picture σ y color L (keep fs) (cut s') (cut r') q →
    Swaps σ y color R (cut s) (cut s') a → Swaps σ y color R' (cut r) (cut r') b →
    Square A a b p q

theorem by_parts {p q a b} (hp : Picture σ y color K es s r p)
    (hq : Picture σ y color L fs s' r' q)
    (he : ∀ e ∈ es, Respects D e.move) (hf : ∀ e ∈ fs, Respects D e.move)
    (ha : Swaps σ y color R s s' a) (hb : Swaps σ y color R' r r' b)
    (sa : BySwaps (Switch D R) s s') (sb : BySwaps (Switch D R') r r')
    (hi : ∀ d, Parts σ y color K L A D R R' es fs s r s' r' d) : Square A a b p q := by
  obtain ⟨P,hP,P'⟩ := hp.layered he
  obtain ⟨Q,hQ,Q'⟩ := hq.layered hf
  obtain ⟨U,hU,U'⟩ := lifted_cross ha sa A
  obtain ⟨W,hW,W'⟩ := lifted_cross hb sb A
  apply ((hP.stack hW).cast (hU.stack hQ)).mp
  change (P.stack W).full = (U.stack Q).full
  apply Diagram.ext
  intro d
  obtain ⟨p',hp',e⟩ := P' (only d)
  obtain ⟨q',hq',f⟩ := Q' (only d)
  obtain ⟨u,hu,eu⟩ := U' d
  obtain ⟨w,hw,ew⟩ := W' d
  exact ((e.stack ew).cast (eu.stack f)).mpr (hi d hp'.script hq'.script hu hw)

theorem paste_square {p : Bridge σ y color s r} {q : Bridge σ y color r l}
    {p' : Bridge σ y color s' r'} {q' : Bridge σ y color r' l'}
    {a b c} (e : Square A a b p p') (f : Square A b c q q') :
    Square A a c (.stack p q) (.stack p' q') := by
  unfold Square at *
  rw [stack,stack,Category.assoc,f,← Category.assoc,e,Category.assoc]

theorem close_square {p q : Bridge σ y color [] []} {a b} (e : Square A a b p q)
    (ha : Swaps σ y color R [] [] a) (hb : Swaps σ y color R' [] [] b) :
    Isotopic p q := by
  unfold Square at e
  rw [crossTo_wires ha,crossTo_wires hb,gauge,Category.comp_id,Category.id_comp] at e
  exact iso_of_translate e

end LeanK6.Divisibility.Slabs
end

