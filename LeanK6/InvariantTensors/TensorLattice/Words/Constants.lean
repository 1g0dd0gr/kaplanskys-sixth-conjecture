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

public import LeanK6.InvariantTensors.TensorLattice.Words.Closure

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

abbrev Supports (u v : W S) (a : Matrix (T.X v).V (T.X u).V k) :=
  Robust T N fun G => T.supported (lifts T G) u v a

theorem by_blocks (u v : W S) {a : Matrix (T.X v).V (T.X u).V k}
    (h : Free hs (T.frame u) (T.frame v) a)
    (hc : ∀ (i : (blocks T u).I) (j : (blocks T v).I),
      (blocks T v).proj j * a * (blocks T u).inc i = 0 ∨
      Free hs (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j))
        ((blocks T v).proj j * a * (blocks T u).inc i)) : Supports T N u v a := by
  let f : T.hom u v := ⟨a,T.legal h⟩
  have he := Eventually.all fun i : (blocks T u).I => Eventually.all fun j : (blocks T v).I =>
    constant_test T N ((blocks T u).part i) ((blocks T v).part j)
      ((blocks T u).block (blocks T v) i j f) (hc i j)
  exact Robust.imp he fun G hG => hG.mono fun n hn =>
    ⟨f.property,(mem_lattice O _ f).mp ((mem_large T (G n) u v f).mpr hn)⟩

theorem by_columns (u v : W S) {a : Matrix (T.X v).V (T.X u).V k}
    (h : Free hs (T.frame u) (T.frame v) a)
    (hc : ∀ i : (blocks T u).I, ∃ (j : (blocks T v).I) (c : Matrix
      (T.X ((blocks T v).word j)).V (T.X ((blocks T u).word i)).V k),
      Free hs (T.frame ((blocks T u).word i)) (T.frame ((blocks T v).word j)) c ∧
        a * (blocks T u).inc i = (blocks T v).inc j * c) : Supports T N u v a := by
  apply by_blocks T N u v h
  intro i l
  obtain ⟨j,c,hc,e⟩ := hc i
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc]
  by_cases he : l = j
  · subst l
    rw [Blocks.same,Matrix.one_mul]
    exact .inr hc
  rw [Blocks.off _ _ _ he,Matrix.zero_mul]
  exact .inl rfl

theorem ident (u : W S) : Supports T N u u 1 := by
  apply by_columns T N u u (.ident _)
  exact fun i => ⟨i,_,.ident _,by rw [Matrix.one_mul,Matrix.mul_one]⟩

theorem inc {m : ℕ} (u : Fin m → W S) (i : Fin m) :
    Supports T N (u i) (.sum u) (insertCell (fun j => T.X (u j)) i) := by
  apply by_columns T N (u i) (.sum u) (.inc (fun j => T.frame (u j)) i)
  intro j
  refine ⟨⟨i,j⟩,_,.ident (T.frame ((blocks T (u i)).word j)),?_⟩
  exact (Matrix.mul_one _).symm

theorem proj {m : ℕ} (u : Fin m → W S) (i : Fin m) :
    Supports T N (.sum u) (u i) (removeCell (fun j => T.X (u j)) i) := by
  apply by_blocks T N (.sum u) (u i) (.proj (fun j => T.frame (u j)) i)
  rintro ⟨j,l⟩ r
  change (blocks T (u i)).proj r * removeCell (fun j => T.X (u j)) i *
      (insertCell (fun j => T.X (u j)) j * (blocks T (u j)).inc l) = 0 ∨
    Free hs (T.frame ((blocks T (u j)).word l)) (T.frame ((blocks T (u i)).word r))
      ((blocks T (u i)).proj r * removeCell (fun j => T.X (u j)) i *
        (insertCell (fun j => T.X (u j)) j * (blocks T (u j)).inc l))
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell _ _)]
  by_cases e : j = i
  · subst j
    rw [Site.cell_same,Matrix.one_mul]
    by_cases h : r = l
    · subst r
      rw [Blocks.same]
      exact .inr (.ident _)
    rw [Blocks.off _ _ _ h]
    exact .inl rfl
  rw [Site.cell_diff _ _ _ e,Matrix.zero_mul,Matrix.mul_zero]
  exact .inl rfl

theorem dunit : Supports T N (.dual .unit) .unit (1 : Matrix Unit Unit k) := by
  apply by_columns T N (.dual .unit) .unit .dunit
  intro i
  refine ⟨(),_,.dunit,?_⟩
  change (1 : Matrix Unit Unit k) * (1 : Matrix Unit Unit k)ᵀ = (1 : Matrix Unit Unit k) * (1 : Matrix Unit Unit k)
  rw [Matrix.transpose_one]

theorem dunitInv : Supports T N .unit (.dual .unit) (1 : Matrix Unit Unit k) := by
  apply by_columns T N .unit (.dual .unit) .dunitInv
  intro i
  refine ⟨(),_,.dunitInv,?_⟩
  change (1 : Matrix Unit Unit k) * (1 : Matrix Unit Unit k) = (1 : Matrix Unit Unit k)ᵀ * (1 : Matrix Unit Unit k)
  rw [Matrix.transpose_one]

theorem pivot (u : W S) : Supports T N u u.dual.dual (1 : Matrix (T.X u).V (T.X u).V k) := by
  apply by_columns T N u u.dual.dual (.pivot _)
  intro i
  refine ⟨i,_,.pivot (T.frame ((blocks T u).word i)),?_⟩
  change (1 : Matrix (T.X u).V (T.X u).V k) * (blocks T u).inc i = ((blocks T u).inc i)ᵀᵀ *
    (1 : Matrix (T.X ((blocks T u).word i)).V (T.X ((blocks T u).word i)).V k)
  rw [Matrix.transpose_transpose,Matrix.one_mul,Matrix.mul_one]

theorem pivotInv (u : W S) : Supports T N u.dual.dual u (1 : Matrix (T.X u).V (T.X u).V k) := by
  apply by_columns T N u.dual.dual u (.pivotInv (T.frame u))
  intro i
  refine ⟨i,_,.pivotInv (T.frame ((blocks T u).word i)),?_⟩
  change (1 : Matrix (T.X u).V (T.X u).V k) * ((blocks T u).inc i)ᵀᵀ = (blocks T u).inc i *
    (1 : Matrix (T.X ((blocks T u).word i)).V (T.X ((blocks T u).word i)).V k)
  rw [Matrix.transpose_transpose,Matrix.one_mul,Matrix.mul_one]

end LeanK6.Divisibility.SimpleWords
