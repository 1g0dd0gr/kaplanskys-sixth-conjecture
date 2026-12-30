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

public import LeanK6.LinkInvariants.RibbonTangles.Signed
public import LeanK6.LinkInvariants.RibbonTangles.Vectors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Cables with ordered free ends (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.TraceBounds.AntipodeTrace LeanK6.IntegralTensors.Orbit

variable [CharZero K] [∀ i, NeZero (d i)]


namespace Pack

variable {I : Type*} {m : I → ℕ} {L : Integral K J}
    (A : ∀ i, Cable ρ T hs L (m i)) {s t : List I}
    {E : Type} {c : E → I} {u v w z : List E}


/-- A right-associated bundle with a final unit, including the empty word. -/
def bundle : List I → Signed ρ T hs
  | [] => Signed.unit
  | i :: s => (A i).X.tensor (bundle s)

attribute [local implicit_reducible] bundle

def col : (s : List I) → WordIndex m s → Matrix (bundle A s).V Unit K
  | [], _ => (1 : Matrix Unit Unit K)
  | i :: s, x =>
      let a := (splitHead m i s).symm x
      tall ((A i).col a.1) (col s a.2)

def row : (s : List I) → WordIndex m s → Matrix Unit (bundle A s).V K
  | [], _ => (1 : Matrix Unit Unit K)
  | i :: s, x =>
      let a := (splitHead m i s).symm x
      wide ((A i).row a.1) (row s a.2)

theorem col_head (i : I) (x : Fin (m i) × WordIndex m s) :
    col A (i :: s) (splitHead m i s x) = tall ((A i).col x.1) (col A s x.2) := by
  rw [col,Equiv.symm_apply_apply]

theorem row_head (i : I) (x : Fin (m i) × WordIndex m s) :
    row A (i :: s) (splitHead m i s x) = wide ((A i).row x.1) (row A s x.2) := by
  rw [row,Equiv.symm_apply_apply]

theorem col_hom (s : List I) (x : WordIndex m s) :
    Rep.Hom (Rep.unit K J) (bundle A s).P (col A s x) := by
  induction s with
  | nil => exact Rep.identity (Rep.unit K J)
  | cons i s ih =>
      obtain ⟨y,rfl⟩ := (splitHead m i s).surjective x
      rw [col_head]
      exact tall_hom _ _ ((A i).vertex _) (ih _)

theorem row_hom (s : List I) (x : WordIndex m s) :
    Rep.Hom (bundle A s).P (Rep.unit K J) (row A s x) := by
  induction s with
  | nil => exact Rep.identity (Rep.unit K J)
  | cons i s ih =>
      obtain ⟨y,rfl⟩ := (splitHead m i s).surjective x
      rw [row_head]
      exact wide_hom _ _ ((A i).covector _) (ih _)

abbrev ends (c : E → I) (u : List E) := bundle A (u.map c)

abbrev up (c : E → I) (u : List E) (x : Choice m c) :=
  col A (u.map c) (pick m c u x)

abbrev down (c : E → I) (u : List E) (x : Choice m c) :=
  row A (u.map c) (pick m c u x)

theorem up_cons (e : E) (x : Choice m c) :
    up A c (e :: u) x = tall ((A (c e)).col (x e)) (up A c u x) :=
  col_head A (c e) (x e, pick m c u x)

theorem down_cons (e : E) (x : Choice m c) :
    down A c (e :: u) x = wide ((A (c e)).row (x e)) (down A c u x) :=
  row_head A (c e) (x e, pick m c u x)

def values (f : Matrix (bundle A t).V (bundle A s).V K) : Array K m s t :=
  fun y x => (row A t y * f * col A s x) () ()

def drawn : Diag K m := fun s t F =>
  ∃ f, Signed.Arrow (bundle A s) (bundle A t) f ∧ F = values A f

theorem show_iff {F : Chart K m c} :
    Shows (drawn A) c u v F ↔
      ∃ f, Signed.Arrow (ends A c u) (ends A c v) f ∧
        ∀ x y, F x y = (down A c v y * f * up A c u x) () () := by
  constructor
  · intro h
    obtain ⟨_,⟨f,hf,rfl⟩,hF⟩ := h.read
    exact ⟨f,hf,hF⟩
  · rintro ⟨f,hf,hF⟩
    exact Shows.of_read (values A (s := u.map c) (t := v.map c) f) ⟨f,hf,rfl⟩ hF

end Pack
end LeanK6.Ribbon
