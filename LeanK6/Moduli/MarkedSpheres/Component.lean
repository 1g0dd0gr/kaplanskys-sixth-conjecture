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

public import LeanK6.Moduli.MarkedSpheres.Roots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {C : Tree m} {S : Cluster m} {a b i j k : Fin m} {x : Stable m r}

structure Component (C : Tree m) (S : Cluster m) (r : ℕ) where
  w : Fin m → Fin m → ℂ
  symm : ∀ i j, w i j = w j i
  pos : ∀ i ∈ S, ∀ j ∈ S, ↑(sign i j) * w i j ^ r = C.point S j - C.point S i

namespace Component

theorem nonzero (u : Component C S r) (f : C.Fork S i j) : u.w i j ≠ 0 := by
  intro z
  by_cases h : r = 0
  · have eq := u.pos i f.left i f.left
    simp [sign,h] at eq
  have eq := u.pos i f.left j f.right
  rw [z,zero_pow h,mul_zero] at eq
  exact f.split (sub_eq_zero.mp eq.symm).symm

variable [NeZero r]

theorem vanishes (u : Component C S r) (hi : i ∈ S) (hj : j ∈ S)
    (h : C.point S i = C.point S j) : u.w i j = 0 := by
  have eq := u.pos i hi j hj
  rw [h,sub_self] at eq
  exact (pow_eq_zero_iff (NeZero.ne r)).mp ((mul_eq_zero.mp eq).resolve_left (Units.ne_zero _))

theorem realize (e : project x = C.coord) (v : S ∈ C.vertices) :
    ∃ u : Component C S r, ∀ i j, C.Fork S i j → ∀ k ∈ S,
      x.val i k j = ((u.w i k / u.w i j : ℂ) : OnePoint ℂ) := by
  obtain ⟨a,b,f⟩ := C.at_vertex v
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq
    ((C.point S b - C.point S a) / (sign a b : ℂ)) (NeZero.pos r)
  have nz : d ≠ 0 := fun h => by
    rw [h,zero_pow (NeZero.ne r)] at hd
    exact div_ne_zero (sub_ne_zero.mpr f.split.symm) (Units.ne_zero _) hd.symm
  let u : Component C S r := {
    w := fun i j => rootRate x a b i j * d
    symm := fun i j => by rw [rootRate_symm x a b i j]
    pos := fun i hi j hj => by
      have eq := rate_power e f hi hj
      rw [normalize,normalize,← sub_div,sub_sub_sub_cancel_right] at eq
      rw [mul_pow,hd]
      calc
        _ = (↑(sign i j) / (sign a b : ℂ) * rootRate x a b i j ^ r) *
            (C.point S b - C.point S a) := by ring
        _ = _ := by rw [eq,div_mul_cancel₀ _ (sub_ne_zero.mpr f.split.symm)] }
  refine ⟨u,fun i j g k hk => ?_⟩
  have n : rootRate x a b i j ≠ 0 := fun h => u.nonzero g (by change _ * d = 0; rw [h,zero_mul])
  have t := (rate_limit e f g.left hk).div (rate_limit e f g.left g.right) n
  have p := finite_at e g hk
  have s : value (x.val i k j) = rootRate x a b i k / rootRate x a b i j := by
    refine tendsto_nhds_unique_of_eventuallyEq (ratio_limit p) t (Eventually.of_forall fun q => ?_)
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (q.ne a b f.ne)]
  change _ = ((rootRate x a b i k * d / (rootRate x a b i j * d) : ℂ) : OnePoint ℂ)
  rw [mul_div_mul_right _ _ nz,← s,coe_value p]

end Component

abbrev Branches (C : Tree m) (r : ℕ) := ∀ S, S ∈ C.vertices → Component C S r

namespace Branches

def coord (B : Branches C r) : Ratios m := fun i k j =>
  if h : i ≠ j then
    if k ∈ C.join i j then
      let w := (B (C.join i j) (C.fork h).vertex).w
      ((w i k / w i j : ℂ) : OnePoint ℂ)
    else OnePoint.infty
  else ((0 : ℂ) : OnePoint ℂ)

theorem formula (B : Branches C r) (f : C.Fork S i j) (k : Fin m) :
    coord B i k j = if k ∈ S then
      (((B S f.vertex).w i k / (B S f.vertex).w i j : ℂ) : OnePoint ℂ)
    else OnePoint.infty := by
  have h := f.join_eq
  subst S
  rw [coord,dite_eq_left f.ne]

theorem diagonal (x : Stable m r) (i k : Fin m) : x.val i k i = ((0 : ℂ) : OnePoint ℂ) := by
  have p : Tendsto Roots.toStable (stalk x) (𝓝 x) := tendsto_comap
  exact tendsto_nhds_unique_of_eventuallyEq (((coord_continuous i k i).tendsto x).comp p)
    tendsto_const_nhds (Eventually.of_forall fun u => by
      change ((u.w i k / u.w i i : ℂ) : OnePoint ℂ) = _
      rw [u.diag,div_zero])

theorem exists_coord [NeZero r] (e : project x = C.coord) : ∃ B : Branches C r, x.val = coord B := by
  choose B hB using fun S v => Component.realize e (S:=S) v
  refine ⟨B,?_⟩
  funext i k j
  by_cases g : i = j
  · subst j
    simp [coord,diagonal]
  have f := C.fork g
  rw [formula B f]
  by_cases h : k ∈ C.join i j
  · rw [ite_eq_left h]
    exact hB _ f.vertex i j f k h
  rw [ite_eq_right h]
  by_contra ne
  have hh := project_finite.mpr ne
  rw [e,f.formula,ite_eq_right h] at hh
  exact hh rfl

end Branches

end LeanK6.Divisibility.Moduli
end
