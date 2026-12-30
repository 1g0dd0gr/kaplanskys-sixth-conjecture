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

public import LeanK6.Moduli.Stacks.Orbifolds.Atlas
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open scoped unitInterval

namespace WeightedLine

structure Obj where
  u : ℂ
  v : ℂ
  ok : u ≠ 0 ∨ v ≠ 0

@[ext]
theorem Obj.ext {x y : Obj} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x
  cases y
  congr

instance : Groupoid.{0} Obj where
  Hom x y := {g : ℂ // g ≠ 0 ∧ g * y.u = x.u ∧ g ^ 2 * y.v = x.v}
  id x := ⟨1,by simp⟩
  comp g h := ⟨g.val * h.val,mul_ne_zero g.property.1 h.property.1,by
    rw [mul_assoc,h.property.2.1,g.property.2.1],by
    rw [mul_pow,mul_assoc,h.property.2.2,g.property.2.2]⟩
  id_comp g := Subtype.ext (one_mul _)
  comp_id g := Subtype.ext (mul_one _)
  assoc g h i := Subtype.ext (mul_assoc _ _ _)
  inv g := ⟨g.val⁻¹,inv_ne_zero g.property.1,
    (congrArg (g.val⁻¹ * ·) g.property.2.1.symm).trans (inv_mul_cancel_left₀ g.property.1 _),
    by
      rw [inv_pow]
      exact (congrArg ((g.val ^ 2)⁻¹ * ·) g.property.2.2.symm).trans
        (inv_mul_cancel_left₀ (pow_ne_zero 2 g.property.1) _)⟩
  inv_comp g := Subtype.ext (inv_mul_cancel₀ g.property.1)
  comp_inv g := Subtype.ext (mul_inv_cancel₀ g.property.1)

def coords (x : Obj) : ℂ × ℂ := (x.u,x.v)

instance objTopology : TopologicalSpace Obj := TopologicalSpace.induced coords inferInstance

def arrowCoords (g : Arrow Obj) : Obj × Obj × ℂ := (g.src,g.tgt,g.hom.val)

instance arrowTopology : TopologicalSpace (Arrow Obj) :=
  TopologicalSpace.induced arrowCoords inferInstance

def atlas : Atlas where
  Obj := Obj
  source := (continuous_induced_dom (f := arrowCoords)).fst
  target := (continuous_induced_dom (f := arrowCoords)).snd.fst
  unit := continuous_induced_rng.mpr (continuous_id.prodMk (continuous_id.prodMk continuous_const))

theorem stabilizer (x : Obj) (g : x ⟶ x) : g.val = 1 ∨ g.val = -1 := by
  rcases x.ok with hu|hv
  · exact Or.inl (mul_right_cancel₀ hu (g.property.2.1.trans (one_mul x.u).symm))
  · exact sq_eq_one_iff.mp (mul_right_cancel₀ hv (g.property.2.2.trans (one_mul x.v).symm))

instance finite_stabilizer (x : Obj) : Finite (x ⟶ x) := by
  let f : (x ⟶ x) → (↑({1,-1} : Finset ℂ) : Set ℂ) :=
    fun g => ⟨g.val,by simpa only [Finset.mem_coe,Finset.mem_insert,
      Finset.mem_singleton] using stabilizer x g⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun w : (↑({1,-1} : Finset ℂ) : Set ℂ) => w.val) h))

def pole : Obj := ⟨0,1,Or.inr one_ne_zero⟩
def involution : pole ⟶ pole := ⟨(-1 : ℂ),by simp [pole]⟩

theorem nontrivial : involution ≠ 𝟙 pole := by
  intro h
  have e : (-1 : ℂ) = 1 := congrArg Subtype.val h
  norm_num at e

theorem arrow_ext {g h : Arrow Obj} (s : g.src = h.src) (t : g.tgt = h.tgt)
    (v : g.hom.val = h.hom.val) : g = h := by
  cases g
  cases h
  dsimp only at *
  subst_vars
  congr
  exact Subtype.ext v

def arc := Circle.path 1 (-1)

def onOrbit (z : Circle) : Obj := ⟨0,(z : ℂ)^2,Or.inr (pow_ne_zero 2 z.coe_ne_zero)⟩

def transition (z : Circle) : Arrow Obj :=
  ⟨onOrbit z,pole,⟨z,z.coe_ne_zero,by simp [onOrbit,pole],by simp [onOrbit,pole]⟩⟩

theorem transition_continuous : Continuous transition := by
  have ho : Continuous onOrbit := continuous_induced_rng.mpr
    (continuous_const.prodMk ((continuous_subtypeVal (X := ℂ)).pow 2))
  exact continuous_induced_rng.mpr (ho.prodMk (continuous_const.prodMk continuous_subtypeVal))

def sweep : Path (⟨pole,pole,𝟙 pole⟩ : Arrow Obj) (⟨pole,pole,involution⟩ : Arrow Obj) where
  toFun t := transition (arc t)
  continuous_toFun := transition_continuous.comp arc.continuous
  source' := by
    rw [arc.source]
    exact arrow_ext (Obj.ext rfl (by simp [transition,onOrbit,pole])) rfl rfl
  target' := by
    rw [arc.target]
    exact arrow_ext (Obj.ext rfl (by simp [transition,onOrbit,pole])) rfl rfl

def filling (s : ℂ) (z : Circle) : Obj where
  u := s * (1-s) * ((z : ℂ)^2 - 1)
  v := (1-s) * (z : ℂ)^2 + s
  ok := by
    by_cases h : s * (1-s) * ((z : ℂ)^2 - 1) = 0
    · right
      simp only [mul_eq_zero,sub_eq_zero] at h
      rcases h with (e|e)|e
      · simp [e,pow_ne_zero 2 z.coe_ne_zero]
      · simp [← e]
      · simp [e]
    · exact Or.inl h

def contractOrbit : Path.Homotopy (sweep.map atlas.source) (Path.refl pole) where
  toFun t := filling t.1.val (arc t.2)
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : I × I => ( (t.1.val : ℂ) * (1-t.1.val) *
      ((arc t.2 : ℂ)^2 - 1), (1-(t.1.val : ℂ)) * (arc t.2 : ℂ)^2 + t.1.val))
    fun_prop
  map_zero_left t := by
    change filling ((0 : I).val : ℂ) (arc t) = onOrbit (arc t)
    apply Obj.ext <;> simp [filling,onOrbit]
  map_one_left t := by
    change filling ((1 : I).val : ℂ) (arc t) = pole
    apply Obj.ext <;> simp [filling,pole]
  prop' s t ht := by
    change filling (s.val : ℂ) (arc t) = onOrbit (arc t)
    rcases ht with rfl|ht
    · rw [arc.source]
      apply Obj.ext <;> simp [filling,onOrbit]
    · have e : t = 1 := ht
      rw [e,arc.target]
      apply Obj.ext <;> simp [filling,onOrbit]

theorem killed : atlas.inertia pole involution = 𝟙 (atlas.vertex pole) := by
  have h := atlas.square sweep
  have e : atlas.segment ⟦sweep.map atlas.source⟧ = 𝟙 (atlas.vertex pole) :=
    (congrArg (fun p : Path.Homotopic.Quotient pole pole => atlas.segment p)
      (_root_.Quotient.sound ⟨contractOrbit⟩)).trans (atlas.segment_refl pole)
  change atlas.segment ⟦sweep.map atlas.source⟧ ≫ atlas.jump involution =
    atlas.jump (𝟙 pole) ≫ atlas.segment (.refl pole) at h
  rw [e,atlas.jump_id,atlas.segment_refl,Category.id_comp,Category.id_comp] at h
  exact h

theorem not_injective : ¬ Function.Injective (atlas.inertia pole) := by
  intro h
  exact nontrivial (h (killed.trans (atlas.jump_id pole).symm))

end WeightedLine

end LeanK6.Divisibility.Orbifold
end
