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

public import LeanK6.Moduli.Stacks.StackMaps.NaturalMorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

structure Residues (A D Z : Presentation) where
  W : Affine
  p : Regular W (A.U.prod D.U)
  z : Z.U.I → W.Coord
  r : Z.R.I → (RefinedArrow.space A D p).Coord

variable {A D Z : Presentation}

namespace NaturalMorphism

def residues (f : NaturalMorphism A D Z) : Residues A D Z where
  W := f.W
  p := f.p
  z := (f.z.app f.W.universal).val
  r := (f.r.asMap.app (RefinedArrow.space A D f.p).universal).val

theorem residues_injective (A D Z : Presentation) :
    Function.Injective (residues (A:=A) (D:=D) (Z:=Z)) := by
  rintro ⟨W,hW,p,hp,c,z,r,l⟩ ⟨W',hW',p',hp',c',z',r',l'⟩ e
  simp only [residues,Residues.mk.injEq] at e
  rcases e with ⟨eW,ep,ez,er⟩
  subst W'
  have : p = p' := eq_of_heq ep
  subst p'
  have : z = z' := NaturalMap.eq_iff.mpr (Subtype.ext (eq_of_heq ez))
  subst z'
  have : r = r' := (NaturalArrow.equiv A D Z p).injective
    (NaturalMap.eq_iff.mpr (Subtype.ext (eq_of_heq er)))
  subst r'
  rfl

end NaturalMorphism

namespace Morphism

def residues (f : Morphism A D Z) : Residues A D Z where
  W := f.W
  p := f.p
  z i := Ideal.Quotient.mk f.W.relations (f.z.pol i)
  r i := Ideal.Quotient.mk (RefinedArrow.space A D f.p).relations (f.r.pol i)

theorem toNatural_residues (f : Morphism A D Z) : f.toNatural.residues = f.residues := by
  have hz : (f.z.toNatural.app f.W.universal).val =
      fun i => Ideal.Quotient.mk f.W.relations (f.z.pol i) :=
    funext fun i => Affine.universal_eval (f.z.pol i)
  have hr : (f.r.toNatural.asMap.app (RefinedArrow.space A D f.p).universal).val =
      fun i => Ideal.Quotient.mk (RefinedArrow.space A D f.p).relations (f.r.pol i) := by
    rw [ArrowTable.toNatural,NaturalArrow.asMap_ofMap]
    exact funext fun i => Affine.universal_eval (X:=RefinedArrow.space A D f.p) (f.r.pol i)
  simp only [NaturalMorphism.residues,toNatural,residues,hz,hr]

theorem residues_eq_iff (f g : Morphism A D Z) :
    f.residues = g.residues ↔ f.toNatural = g.toNatural := by
  rw [← toNatural_residues,← toNatural_residues]
  exact (NaturalMorphism.residues_injective A D Z).eq_iff

def congruence (A D Z : Presentation) : Setoid (Morphism A D Z) :=
  Setoid.ker residues

theorem congruence_iff {W : Affine} (hW : Smooth W (A.dim+D.dim))
    {p : Regular W (A.U.prod D.U)} (hp : Etale p) (cover : Function.Surjective p.map)
    {z z' : Regular W Z.U} {r r' : ArrowTable A D Z W p}
    (l : ∀ (K : Type) [CommRing K] [Algebra ℂ K], FunctorLaws z r K)
    (l' : ∀ (K : Type) [CommRing K] [Algebra ℂ K], FunctorLaws z' r' K) :
    (congruence A D Z).r ⟨W,hW,p,hp,cover,z,r,l⟩ ⟨W,hW,p,hp,cover,z',r',l'⟩ ↔
      (∀ i, z.pol i - z'.pol i ∈ W.relations) ∧
      (∀ i, r.pol i - r'.pol i ∈ (RefinedArrow.space A D p).relations) := by
  change (Morphism.mk W hW p hp cover z r l).residues =
    (Morphism.mk W hW p hp cover z' r' l').residues ↔ _
  simp only [residues,Residues.mk.injEq,heq_eq_eq,true_and,funext_iff,Ideal.Quotient.eq]

def equiv (A D Z : Presentation) :
    Quotient (congruence A D Z) ≃ NaturalMorphism A D Z where
  toFun := Quotient.lift toNatural fun f g h => (residues_eq_iff f g).mp h
  invFun f := Quotient.mk _ f.toMorphism
  left_inv q := Quotient.inductionOn q fun f =>
    Quotient.sound ((residues_eq_iff _ _).mpr f.toNatural.toMorphism_toNatural)
  right_inv f := f.toMorphism_toNatural

theorem representative (f : Morphism A D Z) :
    equiv A D Z (Quotient.mk _ f) = f.toNatural := rfl

theorem restore (f : Morphism A D Z) : f.toNatural.toMorphism.residues = f.residues :=
  (residues_eq_iff _ _).mpr f.toNatural.toMorphism_toNatural

end Morphism
end LeanK6.Divisibility.Algebraic
end
