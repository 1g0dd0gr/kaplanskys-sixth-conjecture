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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Nested

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Movies
open CategoryTheory LeanK6.Statements.Links
open Braiding (Row strand flatten)
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7000
variable {C : Type} {a b c d u v w x y z : Row C}

def Bends (p : x*a ⟶ (1 : Row C)) (q : y*b ⟶ (1 : Row C)) (f : a ⟶ b) (g : y ⟶ x) :=
  (𝟙 y ⊛ f) ≫ q = (g ⊛ 𝟙 a) ≫ p

variable {p : x*a ⟶ (1 : Row C)} {q : y*b ⟶ (1 : Row C)} {f : a ⟶ b} {g : y ⟶ x}

theorem Bends.identity (p : x*a ⟶ (1 : Row C)) : Bends p p (𝟙 a) (𝟙 x) := rfl

theorem Bends.under (i : Bends p q f g) (l r : Row C) :
    extend (l*y) r f ≫ extend l r q = extend l (a*r) g ≫ extend l r p := by
  rw [Bends,id_side,side_id] at i
  have h := congrArg (extend l r) i
  simp only [extend_seq,extend_twice] at h
  exact h

theorem Bends.seq {r : z*c ⟶ (1 : Row C)} {h : b ⟶ c} {k : z ⟶ y}
    (i : Bends p q f g) (j : Bends q r h k) : Bends p r (f ≫ h) (k ≫ g) := by
  unfold Bends at *
  rw [← pad_left,Category.assoc,j,← Category.assoc,← exchange,Category.assoc,i,
    ← Category.assoc,pad_right]

theorem Bends.pair {r : u*c ⟶ (1 : Row C)} {s : v*d ⟶ (1 : Row C)}
    {h : c ⟶ d} {k : v ⟶ u} (i : Bends p q f g) (j : Bends r s h k) :
    Bends (a:=a*c) (b:=b*d) (x:=u*x) (y:=v*y)
      (inset u p c ≫ r) (inset v q d ≫ s) (f ⊛ h) (k ⊛ g) := by
  have left : extend (v*y) 1 (f ⊛ h) =
      extend (v*y) c f ≫ extend (v*y*b) 1 h := by
    rw [side,extend_seq,extend_twice,extend_twice];rfl
  have right : extend 1 (a*c) (k ⊛ g) =
      extend v (a*c) g ≫ extend 1 (x*a*c) k := by
    rw [side,interchange,extend_seq,extend_twice,extend_twice];rfl
  have m : extend (v*y*b) 1 h ≫ extend v d q = extend v c q ≫ extend v 1 h :=
    (across v 1 1 q h).symm
  have n : extend v c p ≫ extend 1 c k = extend 1 (x*a*c) k ≫ extend u c p :=
    (across 1 1 c k p).symm
  have z : extend v 1 h ≫ s = extend 1 c k ≫ r := by
    rw [Bends,id_side,side_id] at j
    exact j
  rw [Bends,id_side,side_id,left,right,inset_extend,inset_extend,Category.assoc,
    ← Category.assoc _ _ s,m,Category.assoc,z,← Category.assoc,i.under,Category.assoc,
    ← Category.assoc (extend v c p),n,Category.assoc,Category.assoc]

theorem Bends.inv {h : b ⟶ a} {k : x ⟶ y} (i : Bends p q f g)
    (i₁ : h ≫ f = 𝟙 b) (i₂ : k ≫ g = 𝟙 x) : Bends q p h k := by
  unfold Bends at *
  have m := congrArg ((𝟙 x ⊛ h) ≫ (k ⊛ 𝟙 a) ≫ ·) i
  rw [← Category.assoc (k ⊛ _),exchange,Category.assoc,← Category.assoc,pad_left,i₁,
    side_both,Category.id_comp,← Category.assoc (k ⊛ _),pad_right,i₂,side_both,Category.id_comp] at m
  exact m.symm

end LeanK6.Divisibility.Movies
end

