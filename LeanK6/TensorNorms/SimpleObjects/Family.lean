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

public import LeanK6.TensorNorms.WordNorms.Central

/-! # A complete set of simple central objects and their matrix units -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] (L : S → Letter.{0} t x)

/-- The copy of the simple labelled by a in position i has inclusion u and
projection p. Multiplicities may vanish. -/
structure Decomp (X : Letter.{0} t x) where
  n : S → ℕ
  u : ∀ a, Fin (n a) → Matrix X.V (L a).V K
  p : ∀ a, Fin (n a) → Matrix (L a).V X.V K
  hu : ∀ a i, u a i ∈ Maps (L a) X
  hp : ∀ a i, p a i ∈ Maps X (L a)
  dual : ∀ a i j, p a i * u a j = if i = j then 1 else 0
  complete : ∑ a, ∑ i, u a i * p a i = 1

structure Family : Prop where
  pos : ∀ a, Nonempty (L a).V
  schur : ∀ a (f : Matrix (L a).V (L a).V K), f ∈ Maps (L a) (L a) → ∃ z : K, f = z • 1
  off : ∀ a b, a ≠ b → ∀ f, f ∈ Maps (L a) (L b) → f = 0
  split : ∀ X, Nonempty (Decomp L X)

/-- Matrix isomorphisms of two concrete objects. -/
structure Iso (X Y : Letter.{0} t x) where
  f : Matrix Y.V X.V K
  g : Matrix X.V Y.V K
  hf : f ∈ Maps X Y
  hg : g ∈ Maps Y X
  fg : f * g = 1
  gf : g * f = 1

namespace Iso
variable {X Y W : Letter.{0} t x}

def refl (X : Letter.{0} t x) : Iso X X :=
  ⟨1,1,Maps.ident _,Maps.ident _,Matrix.one_mul _,Matrix.one_mul _⟩

def symm (e : Iso X Y) : Iso Y X :=
  ⟨e.g,e.f,e.hg,e.hf,e.gf,e.fg⟩

def trans (e : Iso X Y) (h : Iso Y W) : Iso X W where
  f := h.f * e.f
  g := e.g * h.g
  hf := Maps.comp h.hf e.hf
  hg := Maps.comp e.hg h.hg
  fg := by rw [Matrix.mul_assoc,← Matrix.mul_assoc e.f,e.fg,Matrix.one_mul,h.fg]
  gf := by rw [Matrix.mul_assoc,← Matrix.mul_assoc h.g,h.gf,Matrix.one_mul,e.gf]

end Iso

variable {L} {R : S → Letter.{0} t x} {X : Letter.{0} t x}

def Decomp.move (P : Decomp L X) (q : ∀ a, Iso (L a) (R a)) : Decomp R X where
  n := P.n
  u a i := P.u a i * (q a).g
  p a i := (q a).f * P.p a i
  hu a i := Maps.comp (P.hu a i) (q a).hg
  hp a i := Maps.comp (q a).hf (P.hp a i)
  dual a i j := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (P.p a i),P.dual]
    split <;> simp [(q a).fg]
  complete := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (q _).g,(q _).gf,Matrix.one_mul,P.complete]

theorem Family.move (H : Family L) (q : ∀ a, Iso (L a) (R a)) : Family R where
  pos a := by
    obtain ⟨i⟩ := H.pos a
    by_contra! h
    have he := congrArg (fun M => M i i) (q a).gf
    simp [Matrix.mul_apply] at he
  schur a f hf := by
    obtain ⟨z,hz⟩ := H.schur a _ (Maps.comp (Maps.comp (q a).hg hf) (q a).hf)
    refine ⟨z,?_⟩
    calc
      f = (q a).f * ((q a).g * f * (q a).f) * (q a).g := by
        rw [Matrix.mul_assoc _ _ (q a).g,Matrix.mul_assoc _ (q a).f,(q a).fg,
          Matrix.mul_one,← Matrix.mul_assoc,(q a).fg,Matrix.one_mul]
      _ = _ := by rw [hz,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,(q a).fg]
  off a b h f hf := by
    have he := H.off a b h _ (Maps.comp (Maps.comp (q b).hg hf) (q a).hf)
    calc
      f = (q b).f * ((q b).g * f * (q a).f) * (q a).g := by
        rw [Matrix.mul_assoc _ _ (q a).g,Matrix.mul_assoc _ (q a).f,(q a).fg,
          Matrix.mul_one,← Matrix.mul_assoc,(q b).fg,Matrix.one_mul]
      _ = _ := by rw [he,Matrix.mul_zero,Matrix.zero_mul]
  split X := (H.split X).map fun P => P.move q

theorem Decomp.disjoint (P : Decomp L X) (H : Family L) (a b : S) (h : a ≠ b)
    (i : Fin (P.n a)) (j : Fin (P.n b)) : P.p a i * P.u b j = 0 :=
  H.off b a (Ne.symm h) _ (Maps.comp (P.hp a i) (P.hu b j))

end LeanK6.Simple
