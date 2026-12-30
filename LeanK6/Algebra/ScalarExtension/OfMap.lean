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

public import LeanK6.Algebra.ScalarExtension.Total

/-! # Transfer of a complete simple family along a specified field embedding -/
public section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField LeanK6.Simple Module

theorem complete_of_map {k E ι S : Type} [Field k] [Field E] [Fintype ι] [Fintype S]
    [DecidableEq ι] [IsAlgClosed E] [CharZero E] {t : Table ι} (φ : k →+* E)
    {H J : Type} [Ring H] [HopfAlgebra k H] {b : Basis ι k H} (hb : Fits b t)
    [Ring J] [HopfAlgebra E J] {c : Basis ι E J} (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode E (A := J)))
    (h : φ ∘ read b = read c)
    {L : S → Letter.{0} t (read b)} (A : Family L) :
    Family (fun a => send φ h (L a)) := by
  let : Algebra k E := φ.toAlgebra
  exact complete hb hc hs h A

end LeanK6.ChangeField
