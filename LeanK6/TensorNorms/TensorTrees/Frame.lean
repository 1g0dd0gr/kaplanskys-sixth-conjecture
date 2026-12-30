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

public import LeanK6.TensorNorms.SimpleObjects.Trace
public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-! # Labelled tree bases

The multiplicity indices are fixed by the binary tree and the fusion
rules. Keeping these finite types explicit permits comparison of the
same matrix units at all finite stages and over the limiting field.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple
open scoped Kronecker
set_option maxHeartbeats 200000

structure Copies (S : Type) where
  I : S → Type
  [fin : ∀ a, Fintype (I a)]
  [dec : ∀ a, DecidableEq (I a)]

attribute [instance] Copies.fin Copies.dec

namespace Copies
variable {S : Type} (A B : Copies S)

abbrev Index := Σ a : S, B.I a × A.I a

def singleton [DecidableEq S] (a : S) : Copies S where
  I c := PLift (c = a)

def family (m : S → ℕ) : Copies S where
  I a := Fin (m a)

def flip (star : S → S) : Copies S where
  I a := A.I (star a)

def together {r : ℕ} (C : Fin r → Copies S) : Copies S where
  I a := Σ i, (C i).I a

def product [Fintype S] [DecidableEq S] (m : S → S → S → ℕ) : Copies S where
  I d := Σ a, Σ c, A.I a × B.I c × Fin (m a c d)

def enum (a : S) : Fin (Fintype.card (A.I a)) ≃ A.I a := (Fintype.equivFin _).symm

end Copies

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] (A : Copies S) (L : S → Letter.{0} t x) (X : Letter.{0} t x)

structure Frame where
  u : ∀ a, A.I a → Matrix X.V (L a).V K
  p : ∀ a, A.I a → Matrix (L a).V X.V K
  hu : ∀ a i, u a i ∈ Maps (L a) X
  hp : ∀ a i, p a i ∈ Maps X (L a)
  dual : ∀ a i j, p a i * u a j = if i = j then 1 else 0
  complete : ∑ a, ∑ i, u a i * p a i = 1

namespace Frame
variable {A L X} {B : Copies S} {Y : Letter.{0} t x}
    (P : Frame A L X) (Q : Frame B L Y) (H : Family L)

include H in
theorem disjoint (a b : S) (h : a ≠ b) (i : A.I a) (j : A.I b) :
    P.p a i * P.u b j = 0 :=
  H.off b a (Ne.symm h) _ (Maps.comp (P.hp a i) (P.hu b j))

def toDecomp : Decomp L X where
  n a := Fintype.card (A.I a)
  u a i := P.u a (A.enum a i)
  p a i := P.p a (A.enum a i)
  hu a i := P.hu _ _
  hp a i := P.hp _ _
  dual a i j := by simp only [P.dual,(A.enum a).injective.eq_iff]
  complete := by
    refine Eq.trans ?_ P.complete
    exact Finset.sum_congr rfl fun a _ => (A.enum a).sum_comp (fun i => P.u a i * P.p a i)

variable [DecidableEq S]

def enumeration : P.toDecomp.Index Q.toDecomp ≃ A.Index B :=
  Equiv.sigmaCongrRight fun a => Equiv.prodCongr (B.enum a) (A.enum a)

def matrixUnit (l : A.Index B) : Maps X Y :=
  ⟨Q.u l.1 l.2.1 * P.p l.1 l.2.2,Maps.comp (Q.hu _ _) (P.hp _ _)⟩

def basis : Basis (A.Index B) K (Maps X Y) :=
  (P.toDecomp.basis Q.toDecomp H).reindex (P.enumeration Q)

theorem basis_apply (l : A.Index B) : P.basis Q H l = P.matrixUnit Q l := by
  obtain ⟨j,rfl⟩ := (P.enumeration Q).surjective l
  rw [basis,Basis.reindex_apply,Equiv.symm_apply_apply,Decomp.basis_apply]
  rfl

theorem component (f : Maps X Y) (a : S) (i : B.I a) (j : A.I a) :
    Q.p a i * f.val * P.u a j = (P.basis Q H).repr f ⟨a,i,j⟩ • 1 := by
  obtain ⟨i,rfl⟩ := (B.enum a).surjective i
  obtain ⟨j,rfl⟩ := (A.enum a).surjective j
  change _ = (P.basis Q H).repr f (P.enumeration Q ⟨a,i,j⟩) • 1
  rw [basis,Basis.repr_reindex_apply,Equiv.symm_apply_apply,Decomp.basis_repr]
  exact P.toDecomp.scalar Q.toDecomp H f a i j

theorem trace_unit (f : Maps X Y) (a : S) (i : B.I a) (j : A.I a) :
    trace ((Q.matrixUnit P ⟨a,j,i⟩).val * f.val) =
      (P.basis Q H).repr f ⟨a,i,j⟩ * (Fintype.card (L a).V : K) := by
  change trace (P.u a j * Q.p a i * f.val) = _
  rw [Matrix.mul_assoc,trace_mul_comm,P.component Q H,trace_smul,trace_one]
  rfl

end Frame
end LeanK6.Tree
