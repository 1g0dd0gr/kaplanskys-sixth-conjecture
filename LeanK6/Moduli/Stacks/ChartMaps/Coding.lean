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

public import LeanK6.Moduli.Stacks.Orbifolds.Family
public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}


abbrev GroupOf (B : Orbifold.Atlas) := ∀ t : B.Orb, t ⟶ t

variable {x y z t : B.Orb}

def code (f : x ⟶ y) : GroupOf B := fun u =>
  if h : Nonempty (u ⟶ x) then
    h.some ≫ f ≫ inv (show Nonempty (u ⟶ y) from ⟨h.some ≫ f⟩).some
  else 𝟙 u

theorem code_at (f : x ⟶ y) (h : Nonempty (t ⟶ x)) (k : Nonempty (t ⟶ y)) :
    code f t = h.some ≫ f ≫ inv k.some := dite_eq_left h

theorem code_injective : Function.Injective (code (x:=x) (y:=y)) := by
  intro f g e
  have h : Nonempty (x ⟶ x) := ⟨𝟙 x⟩
  have k : Nonempty (x ⟶ y) := ⟨f⟩
  have u := congrFun e x
  change code f x = code g x at u
  rw [code_at f h k,code_at g h k] at u
  exact (cancel_mono (inv k.some)).mp ((cancel_epi h.some).mp u)

theorem code_id (x : B.Orb) : code (𝟙 x) = 1 := by
  funext t
  by_cases h : Nonempty (t ⟶ x)
  · rw [code_at _ h h,Category.id_comp,IsIso.hom_inv_id]
    rfl
  exact dite_eq_right h

theorem code_comp (f : x ⟶ y) (g : y ⟶ z) : code (f ≫ g) = code f * code g := by
  funext t
  change code (f ≫ g) t = code f t ≫ code g t
  by_cases h : Nonempty (t ⟶ x)
  · let k : Nonempty (t ⟶ y) := ⟨h.some ≫ f⟩
    let r : Nonempty (t ⟶ z) := ⟨k.some ≫ g⟩
    rw [code_at _ h r,code_at f h k,code_at g k r]
    simp only [Category.assoc,IsIso.inv_hom_id_assoc]
  have k : ¬ Nonempty (t ⟶ y) := fun u => h ⟨u.some ≫ inv f⟩
  rw [code,code,code,dite_eq_right h,dite_eq_right h,dite_eq_right k,Category.id_comp]

theorem code_inv (f : x ⟶ y) : code (inv f) = (code f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← code_comp,IsIso.inv_hom_id,code_id]

end LeanK6.Divisibility.ChartMaps
end

