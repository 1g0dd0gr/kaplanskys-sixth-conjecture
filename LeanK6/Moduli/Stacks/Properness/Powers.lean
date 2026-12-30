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

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic.UltrapowerBounds
open Filter Polynomial

variable {α k : Type} (u : Ultrafilter α) [Field k]

def Power (u : Ultrafilter α) (k : Type) := Germ (u : Filter α) k

instance : Field (Power u k) := inferInstanceAs (Field (Germ (u : Filter α) k))

def proj : (α → k) →+* Power u k := Germ.coeRingHom (u : Filter α)

theorem onto : Function.Surjective (proj (k := k) u) :=
  fun z => Germ.inductionOn (l := (u : Filter α)) (β := k) z fun f => ⟨f,rfl⟩

theorem proj_eq {f g : α → k} : proj u f = proj u g ↔ f =ᶠ[(u : Filter α)] g :=
  Germ.coe_eq

theorem proj_zero {f : α → k} : proj u f = 0 ↔ ∀ᶠ i in (u : Filter α), f i = 0 :=
  proj_eq (g := (0 : α → k)) u

instance : Algebra k (Power u k) := ((proj u).comp (Pi.constRingHom α k)).toAlgebra

theorem proj_const (a : k) : proj u (fun _ => a) = algebraMap k (Power u k) a := rfl

private theorem roots [IsAlgClosed k] (p : Polynomial (α → k)) (d : ℕ) (hd : 0 < d)
    (hp : proj u (p.coeff d) ≠ 0) :
    ∃ f : α → k, proj u (p.eval f) = 0 := by
  classical
  let e := Pi.evalRingHom (fun _ : α => k)
  have h (i : α) (hdi : p.coeff d i ≠ 0) : ∃ x : k, (p.map (e i)).eval x = 0 := by
    have nz : (p.map (e i)).coeff d ≠ 0 := by
      rw [coeff_map]
      exact hdi
    have pos := hd.trans_le (le_natDegree_of_ne_zero nz)
    exact IsAlgClosed.exists_root _ (ne_of_gt (natDegree_pos_iff_degree_pos.mp pos))
  let f := fun i : α => if hi : p.coeff d i ≠ 0 then (h i hi).choose else 0
  refine ⟨f,(proj_zero u).mpr ?_⟩
  have he : ∀ᶠ i in (u : Filter α), p.coeff d i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun ht => hp ((proj_zero u).mpr ht))
  exact he.mono fun i hi => by
    change (e i) (p.eval f) = 0
    rw [← eval_map_apply]
    change (p.map (e i)).eval (f i) = 0
    simp only [f, dite_eq_left hi]
    exact (h i hi).choose_spec

instance [IsAlgClosed k] : IsAlgClosed (Power u k) := by
  apply IsAlgClosed.of_exists_root
  intro q m h
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective (proj u) (onto u) q
  have one := m.coeff_natDegree
  rw [coeff_map] at one
  obtain ⟨f,hf⟩ := roots u p _ h.natDegree_pos (by rw [one]; exact one_ne_zero)
  exact ⟨proj u f,(eval_map_apply (proj u) f).trans hf⟩

end LeanK6.Divisibility.Algebraic.UltrapowerBounds
end
