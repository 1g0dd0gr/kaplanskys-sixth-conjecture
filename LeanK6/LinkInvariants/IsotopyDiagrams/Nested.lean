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

public import LeanK6.LinkInvariants.IsotopyDiagrams.Read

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

@[reassoc] theorem across (l m r : Row C) (f : a ⟶ b) (g : c ⟶ d) :
    extend l (m*c*r) f ≫ extend (l*b*m) r g =
      extend (l*a*m) r g ≫ extend l (m*d*r) f := by
  have h := congrArg (extend l r) (interchange (extend 1 m f) g)
  simp only [extend_seq,extend_twice] at h
  exact h

def inset (l : Row C) (f : a ⟶ b) (r : Row C) : l*a*r ⟶ l*b*r :=
  (𝟙 l ⊛ f) ⊛ 𝟙 r

theorem inset_extend (l : Row C) (f : a ⟶ b) (r : Row C) :
    inset l f r = extend l r f := by rw [inset,side_id,id_side,extend_twice];rfl

structure Dual (a x : Row C) (i : (1 : Row C) ⟶ a*x) (e : x*a ⟶ (1 : Row C)) : Prop where
  zig : (i ⊛ 𝟙 a) ≫ (𝟙 a ⊛ e) = 𝟙 a
  zag : (𝟙 x ⊛ i) ≫ (e ⊛ 𝟙 x) = 𝟙 x

variable {i : (1 : Row C) ⟶ a*x} {j : (1 : Row C) ⟶ b*y}
    {e : x*a ⟶ (1 : Row C)} {f : y*b ⟶ (1 : Row C)}

theorem Dual.zig_extend (p : Dual a x i e) :
    extend 1 a i ≫ extend a 1 e = 𝟙 a := by
  rw [← side_id,← id_side,p.zig]

theorem Dual.zag_extend (p : Dual a x i e) :
    extend x 1 i ≫ extend 1 x e = 𝟙 x := by
  rw [← side_id,← id_side,p.zag]

theorem zig_nested (p : Dual a x i e) (q : Dual b y j f) :
    ((i ≫ inset a j x) ⊛ 𝟙 (a*b)) ≫
      (𝟙 (a*b) ⊛ (inset y e b ≫ f)) = 𝟙 (a*b) := by
  rw [inset_extend,inset_extend,side_id,id_side,extend_seq,extend_seq,extend_twice,extend_twice]
  have h : extend a (x*a*b) j ≫ extend (a*(b*y)) b e = extend a b e ≫ extend a b j :=
    across a 1 b j e
  have u : extend 1 (a*b) i ≫ extend a b e = 𝟙 (a*b) := by
    have k := congrArg (extend 1 b) p.zig_extend
    rw [extend_seq,extend_twice,extend_twice] at k
    exact k
  have v : extend a b j ≫ extend (a*b) 1 f = 𝟙 (a*b) := by
    have k := congrArg (extend a 1) q.zig_extend
    rw [extend_seq,extend_twice,extend_twice] at k
    exact k
  rw [Category.assoc,← Category.assoc _ _ (extend (a*b) 1 f)]
  erw [h,Category.assoc,v,Category.comp_id,u]

theorem zag_nested (p : Dual a x i e) (q : Dual b y j f) :
    (𝟙 (y*x) ⊛ (i ≫ inset a j x)) ≫
      ((inset y e b ≫ f) ⊛ 𝟙 (y*x)) = 𝟙 (y*x) := by
  rw [inset_extend,inset_extend,id_side,side_id,extend_seq,extend_seq,extend_twice,extend_twice]
  have h : extend (y*x*a) x j ≫ extend y (b*y*x) e = extend y x e ≫ extend y x j :=
    (across y 1 x e j).symm
  have u : extend (y*x) 1 i ≫ extend y x e = 𝟙 (y*x) := by
    have k := congrArg (extend y 1) p.zag_extend
    rw [extend_seq,extend_twice,extend_twice] at k
    exact k
  have v : extend y x j ≫ extend 1 (y*x) f = 𝟙 (y*x) := by
    have k := congrArg (extend 1 x) q.zag_extend
    rw [extend_seq,extend_twice,extend_twice] at k
    exact k
  rw [Category.assoc,← Category.assoc _ _ (extend 1 (y*x) f)]
  erw [h,Category.assoc,v,Category.comp_id,u]

theorem Dual.tensor (p : Dual a x i e) (q : Dual b y j f) :
    Dual (a*b) (y*x) (i ≫ inset a j x) (inset y e b ≫ f) :=
  ⟨zig_nested p q,zag_nested p q⟩

theorem dual_one (C : Type) : Dual (1 : Row C) 1 (𝟙 _) (𝟙 _) := by
  constructor <;> rw [side_both,side_both,Category.id_comp] <;> rfl

theorem dual_pin (i : End C) : Dual (pin i) (pin (flip i)) (cup i) (cap i) :=
  ⟨snake i,snake' i⟩

end LeanK6.Divisibility.Movies
end

