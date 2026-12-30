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

public import LeanK6.InvariantTensors.IntegralOrbits.Dimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.FieldTheory.FinTrdeg

@[expose] public section
open LeanK6.Divisibility.OrbitClosure IsLocalRing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
namespace LeanK6.Divisibility.OrbitClosure

theorem faithful_of_maximal_height {S D : Type*} [CommRing S] [IsDomain S]
    [CommRing D] [IsDomain D] [Algebra S D] [IsNoetherianRing D]
    (m : Ideal D) [m.IsPrime] [Algebra.QuasiFiniteAt S m]
    (hd : ringKrullDim S ≤ m.height) :
    Function.Injective (algebraMap S D) := by
  obtain ⟨l,hl,hℓ⟩ := m.exists_ltSeries_length_eq_height
  have le (i : Fin (l.length+1)) : (l i).asIdeal ≤ m := by
    change l i ≤ (⟨m,inferInstance⟩ : PrimeSpectrum D)
    rw [← hl]
    exact l.monotone (Fin.le_last _)
  let t : LTSeries (PrimeSpectrum S) :=
    { length := l.length
      toFun := fun j => PrimeSpectrum.comap (algebraMap S D) (l j)
      step := by
        intro i
        have hp : l i.castSucc < l i.succ := l.strictMono Fin.castSucc_lt_succ
        change (l i.castSucc).asIdeal < (l i.succ).asIdeal at hp
        have hq : Algebra.QuasiFiniteAt S (l i.succ).asIdeal :=
          Algebra.QuasiFiniteAt.of_le (le i.succ)
        change (l i.castSucc).asIdeal.under S < (l i.succ).asIdeal.under S
        exact lt_of_le_of_ne (Ideal.comap_mono hp.le)
          (fun e => hp.ne (Algebra.QuasiFiniteAt.eq_of_le_of_under_eq hp.le e)) }
  refine (RingHom.injective_iff_ker_eq_bot _).mpr ?_
  by_contra hk
  have H : (⊥ : PrimeSpectrum S) < t.head := by
    change (⊥ : Ideal S) < (l 0).asIdeal.under S
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hk) (Ideal.comap_mono bot_le)
  have h := Order.LTSeries.length_le_krullDim (t.cons ⊥ H)
  rw [show (t.cons ⊥ H).length = l.length + 1 by change 0 + l.length + 1 = _; rw [zero_add]] at h
  rw [← hℓ] at hd
  have h' := h.trans hd
  norm_cast at h'
  omega

end LeanK6.Divisibility.OrbitClosure
