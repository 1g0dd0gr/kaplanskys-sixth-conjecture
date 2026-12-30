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

public import LeanK6.Rigidity.Coinvariants.Lists

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Coinvariants
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.Statements.Boundary Module LeanK6.PeriodMaps.FourFaces
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 190000
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

theorem moves_iff (m : ℕ) (i k : (pieces C T m).index) :
    contents C T m i = contents C T m k ↔ ∃ f, f ∈ (pieces C T m).moves i k := by
  induction m with
  | zero =>
    constructor
    · intro h
      have e : tally (I:=ι) i = tally k := congrFun h 0
      exact walk_of_perm C T (tally_perm.mp e)
    · rintro ⟨f,hf⟩
      have e : (show List ι from i).Perm k := Walk.perm (C:=C) (T:=T) (f:=f) hf
      exact funext fun _ => tally_perm.mpr e
  | succ m ih =>
    rcases i with ⟨p,i⟩
    rcases k with ⟨q,k⟩
    rw [contents,contents]
    constructor
    · intro h
      have e : tally (I:=ι) p = tally q := by simpa only [Fin.cons_zero] using congrFun h 0
      have d : contents C T m i = contents C T m k := funext fun j => by
        simpa only [Fin.cons_succ] using congrFun h j.succ
      obtain ⟨f,hf⟩ := walk_of_perm C T (tally_perm.mp e)
      obtain ⟨g,hg⟩ := (ih i k).mp d
      exact ⟨TensorProduct.congr f g,f,hf,g,hg,rfl⟩
    · rintro ⟨_,f,hf,g,hg,rfl⟩
      have e : tally (I:=ι) p = tally q :=
        tally_perm.mpr (Walk.perm (C:=C) (T:=T) (f:=f) hf)
      have d := (ih i k).mpr ⟨g,hg⟩
      rw [e,d]

end LeanK6.Divisibility.Coinvariants
end
