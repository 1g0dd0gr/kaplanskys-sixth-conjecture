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

public import LeanK6.InvariantTensors.StructureConstants.Components

/-! # The finite affine coordinates of a marked fusion presentation -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit

variable {S k : Type} [Fintype S] [Field k] (D : Shape S) (F : Rules S)

/-- A presentation retains both directions. This makes all identities in
the structural constants polynomial. -/
structure Presentation (k : Type) where
  M : F.Associator k
  B : ∀ a b c, Matrix (Fin (F.n (b,a,c))) (Fin (F.n (a,b,c))) k
  B' : ∀ a b c, Matrix (Fin (F.n (a,b,c))) (Fin (F.n (b,a,c))) k
  C : ∀ m, Fin (F.n (D.label m)) → k
  E : ∀ m, Fin (F.n (D.label m)) → k

def encode (p : D.Presentation F k) : D.Entry F → k
  | ⟨.assoc a b c d e f false,j,i⟩ =>
    p.M.m a b c d ⟨f,(two F.n (b,c,f) (a,f,d)).symm j⟩
      ⟨e,(two F.n (a,b,e) (e,c,d)).symm i⟩
  | ⟨.assoc a b c d e f true,i,j⟩ =>
    p.M.inv a b c d ⟨e,(two F.n (a,b,e) (e,c,d)).symm i⟩
      ⟨f,(two F.n (b,c,f) (a,f,d)).symm j⟩
  | ⟨.braid a b c false,i,j⟩ =>
    p.B a b c ((single F.n (b,a,c)).symm i) ((single F.n (a,b,c)).symm j)
  | ⟨.braid a b c true,i,j⟩ =>
    p.B' a b c ((single F.n (a,b,c)).symm i) ((single F.n (b,a,c)).symm j)
  | ⟨.marked m false,i,_⟩ => p.C m ((single F.n (D.label m)).symm i)
  | ⟨.marked m true,_,j⟩ => p.E m ((single F.n (D.label m)).symm j)

def decode (x : D.Entry F → k) : D.Presentation F k :=
  ⟨D.assoc F x,D.crossing F x,D.uncrossing F x,D.inclusion F x,D.projection F x⟩

theorem decode_encode (p : D.Presentation F k) : D.decode F (D.encode F p) = p := by
  unfold decode
  have hm : D.assoc F (D.encode F p) = p.M := by
    unfold assoc
    cases h : p.M with
    | mk M N =>
      congr 1
      · funext a b c d
        ext ⟨f,j⟩ ⟨e,i⟩
        simp only [Matrix.of_apply,encode,Equiv.symm_apply_apply,h]
      · funext a b c d
        ext ⟨e,i⟩ ⟨f,j⟩
        simp only [Matrix.of_apply,encode,Equiv.symm_apply_apply,h]
  rw [hm]
  change _ = Presentation.mk p.M p.B p.B' p.C p.E
  congr 1

theorem encode_decode (x : D.Entry F → k) : D.encode F (D.decode F x) = x := by
  have he (i : EmptyIndex F) : emptyIndex F = i := by funext t; exact Fin.elim0 t
  funext ⟨s,i,j⟩
  cases s with
  | assoc a b c d e f r =>
    cases r
    · obtain ⟨i,rfl⟩ := (two F.n (b,c,f) (a,f,d)).surjective i
      obtain ⟨j,rfl⟩ := (two F.n (a,b,e) (e,c,d)).surjective j
      simp only [encode,decode,assoc,Matrix.of_apply,Equiv.symm_apply_apply]
    · obtain ⟨i,rfl⟩ := (two F.n (a,b,e) (e,c,d)).surjective i
      obtain ⟨j,rfl⟩ := (two F.n (b,c,f) (a,f,d)).surjective j
      simp only [encode,decode,assoc,Matrix.of_apply,Equiv.symm_apply_apply]
  | braid a b c r =>
    cases r
    · obtain ⟨i,rfl⟩ := (single F.n (b,a,c)).surjective i
      obtain ⟨j,rfl⟩ := (single F.n (a,b,c)).surjective j
      rfl
    · obtain ⟨i,rfl⟩ := (single F.n (a,b,c)).surjective i
      obtain ⟨j,rfl⟩ := (single F.n (b,a,c)).surjective j
      rfl
  | marked m r =>
    cases r
    · obtain ⟨i,rfl⟩ := (single F.n (D.label m)).surjective i
      rw [← he j]
      rfl
    · obtain ⟨j,rfl⟩ := (single F.n (D.label m)).surjective j
      rw [← he i]
      rfl

end LeanK6.Structure.Shape
