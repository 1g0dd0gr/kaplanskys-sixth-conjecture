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

public import LeanK6.Moduli.Relabeling.TreeIncidence
public import LeanK6.Moduli.RootStacks.Ratios.RatioLaw
public import LeanK6.Moduli.RootStacks.Ratios.Charts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open Moduli Finset
open scoped Classical

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

open Ratios

variable {R S : Type} [CommRing R] [CommRing S]
variable {T : Tree m} {d e : Data m R}

def data (d : Data m R) : Data m R where
  num i k j := d.num (σ.symm i) (σ.symm k) (σ.symm j)
  den i k j := d.den (σ.symm i) (σ.symm k) (σ.symm j)
  coprime i k j := d.coprime (σ.symm i) (σ.symm k) (σ.symm j)
  diag i k := d.diag (σ.symm i) (σ.symm k)
  zero i j := d.zero (σ.symm i) (σ.symm j)
  one h := d.one (σ.symm.injective.ne h)
  reciprocal h g := d.reciprocal (σ.symm.injective.ne h) (σ.symm.injective.ne g)
  flip h k := d.flip (σ.symm.injective.ne h) (σ.symm k)
  chain h g k := d.chain (σ.symm.injective.ne h) (σ.symm.injective.ne g) (σ.symm k)

theorem num_data (d : Data m R) (i k j : Fin m) :
    (data σ d).num i k j = d.num (σ.symm i) (σ.symm k) (σ.symm j) := rfl

theorem den_data (d : Data m R) (i k j : Fin m) :
    (data σ d).den i k j = d.den (σ.symm i) (σ.symm k) (σ.symm j) := rfl

theorem data_push (d : Data m R) (f : R →+* S) :
    data σ (d.push f) = (data σ d).push f := rfl

@[simp] theorem data_symm (d : Data m R) : data σ.symm (data σ d) = d := by
  simp only [data,Equiv.symm_symm,Equiv.symm_apply_apply]

@[simp] theorem data_apply_symm (d : Data m R) : data σ (data σ.symm d) = d :=
  data_symm σ.symm d

theorem rel (h : d.Rel e) : (data σ d).Rel (data σ e) :=
  fun i k j => h (σ.symm i) (σ.symm k) (σ.symm j)

@[simp] theorem rel_iff (d e : Data m R) : (data σ d).Rel (data σ e) ↔ d.Rel e := by
  refine ⟨fun h => ?_,rel σ⟩
  simpa only [data_symm] using rel σ.symm h

theorem read_data (d : Data m R) (i k j : Fin m) :
    (data σ d).read i k j = d.read (σ.symm i) (σ.symm k) (σ.symm j) := rfl

theorem read_data_apply (d : Data m R) (i k j : Fin m) :
    (data σ d).read (σ i) (σ k) (σ j) = d.read i k j := by
  rw [read_data,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem slope_data (d : Data m R) (A B : Distance m) :
    (data σ d).slope A B = d.slope (dist σ.symm A) (dist σ.symm B) := rfl

theorem slope_data_apply (d : Data m R) (A B : Distance m) :
    (data σ d).slope (dist σ A) (dist σ B) = d.slope A B := by
  rw [slope_data,dist_symm,dist_symm]

theorem slope_rel (h : d.Rel e) (A B : Distance m) : d.slope A B = e.slope A B := h.slope A B

theorem fits (h : d.Fits T) : (data σ d).Fits (tree σ T) := by
  intro i j a k hk
  rw [join_back,mem_cluster] at hk
  exact h _ _ (σ.symm.injective.ne a) _ hk

@[simp] theorem fits_iff (d : Data m R) (T : Tree m) :
    (data σ d).Fits (tree σ T) ↔ d.Fits T := by
  refine ⟨fun h => ?_,fits σ⟩
  simpa only [data_symm,tree_symm] using fits σ.symm h

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
