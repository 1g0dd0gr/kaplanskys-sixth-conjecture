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

public import LeanK6.Moduli.MarkedSpheres.Tree
public import LeanK6.Rigidity.SphereActions.Fractions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

def normalize (z : Fin m → ℂ) (i k j : Fin m) : ℂ := (z k - z i) / (z j - z i)

def support (x : Ratios m) (i j : Fin m) : Cluster m := univ.filter fun k =>
  x i k j ≠ OnePoint.infty

theorem mem_support {x : Ratios m} {i j k : Fin m} :
    k ∈ support x i j ↔ x i k j ≠ OnePoint.infty := by simp [support]

namespace Tree
variable (C : Tree m) {S T : Cluster m} {i j k : Fin m}

def coord : Ratios m := fun i k j =>
  if i = j then ((0 : ℂ) : OnePoint ℂ)
  else if k ∈ C.join i j then ((normalize (C.point (C.join i j)) i k j : ℂ) : OnePoint ℂ)
  else OnePoint.infty

@[simp] theorem coord_diag (i k : Fin m) : C.coord i k i = ((0 : ℂ) : OnePoint ℂ) := by
  simp [coord]

variable {C}

theorem Fork.join_eq (f : C.Fork S i j) : C.join i j = S := (C.fork f.ne).unique f

theorem Fork.formula (f : C.Fork S i j) (k : Fin m) :
    C.coord i k j = if k ∈ S then ((normalize (C.point S) i k j : ℂ) : OnePoint ℂ)
      else OnePoint.infty := by
  rw [coord,ite_eq_right f.ne,f.join_eq]

theorem Fork.finite (f : C.Fork S i j) (h : k ∈ S) :
    C.coord i k j = ((normalize (C.point S) i k j : ℂ) : OnePoint ℂ) := by
  rw [f.formula,ite_eq_left h]

theorem Fork.domain (f : C.Fork S i j) : support C.coord i j = S := by
  ext k
  rw [mem_support,f.formula]
  by_cases h : k ∈ S <;> simp [h]

structure Iso (C D : Tree m) : Prop where
  nodes : C.vertices = D.vertices
  affine : ∀ S ∈ C.vertices, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i ∈ S, D.point S i = a * C.point S i + b

variable {D : Tree m}

theorem Iso.fork (e : C.Iso D) (f : C.Fork S i j) : D.Fork S i j := by
  obtain ⟨a,b,ha,h⟩ := e.affine S f.vertex
  refine ⟨e.nodes ▸ f.vertex,f.left,f.right,?_⟩
  rw [h _ f.left,h _ f.right]
  exact fun eq => f.split (mul_left_cancel₀ ha (add_right_cancel eq))

theorem Iso.coord_eq (e : C.Iso D) : C.coord = D.coord := by
  funext i k j
  by_cases h : i = j
  · simp [h]
  have f := C.fork h
  rw [f.formula,(e.fork f).formula]
  by_cases hk : k ∈ C.join i j
  · rw [ite_eq_left hk,ite_eq_left hk,OnePoint.coe_eq_coe]
    obtain ⟨a,b,ha,hz⟩ := e.affine _ f.vertex
    rw [normalize,normalize,hz _ hk,hz _ f.left,hz _ f.right,
      add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub]
    rw [mul_div_mul_left _ _ ha]
  · simp [hk]

theorem same_fork (e : C.coord = D.coord) (f : C.Fork S i j) : D.Fork S i j := by
  have g := D.fork f.ne
  have h : D.join i j = S := g.domain.symm.trans (by rw [← e,f.domain])
  rwa [h] at g

theorem same_vertices (e : C.coord = D.coord) : C.vertices = D.vertices := by
  have sub (A B : Tree m) (he : A.coord = B.coord) : A.vertices ⊆ B.vertices := by
    intro U hu
    obtain ⟨a,b,f⟩ := A.at_vertex hu
    exact (same_fork he f).vertex
  exact Subset.antisymm (sub C D e) (sub D C e.symm)

theorem iso_of_coord (e : C.coord = D.coord) : C.Iso D := by
  refine ⟨same_vertices e,fun S v => ?_⟩
  obtain ⟨i,j,f⟩ := C.at_vertex v
  have g := same_fork e f
  have h₁ := sub_ne_zero.mpr f.split.symm
  have h₂ := sub_ne_zero.mpr g.split.symm
  let a := (D.point S j - D.point S i) / (C.point S j - C.point S i)
  refine ⟨a,D.point S i - a * C.point S i,div_ne_zero h₂ h₁,fun k hk => ?_⟩
  have eq := f.finite hk
  rw [e,g.finite hk,OnePoint.coe_eq_coe,normalize,normalize] at eq
  have cr := (div_eq_div_iff h₂ h₁).mp eq
  dsimp [a]
  field_simp
  linear_combination cr

theorem iso_iff_coord : C.Iso D ↔ C.coord = D.coord := ⟨Iso.coord_eq,iso_of_coord⟩

def isomorphism (m : ℕ) : Setoid (Tree m) where
  r := Iso
  iseqv := ⟨fun _ => iso_of_coord rfl,fun h => iso_of_coord h.coord_eq.symm,
    fun h g => iso_of_coord (h.coord_eq.trans g.coord_eq)⟩

end Tree

abbrev Curves (m : ℕ) := Quotient (Tree.isomorphism m)

def Tree.classOf (C : Tree m) : Curves m := Quotient.mk _ C

def Curves.coords : Curves m → Ratios m := Quotient.lift Tree.coord (fun _ _ (e : Tree.Iso _ _) =>
  e.coord_eq)

theorem Curves.injective : Function.Injective (coords (m := m)) := by
  rintro ⟨C⟩ ⟨D⟩ h
  exact Quotient.sound (Tree.iso_of_coord (C := C) (D := D) h)

end LeanK6.Divisibility.Moduli
end
