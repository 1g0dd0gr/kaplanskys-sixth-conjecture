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

public import LeanK6.Moduli.RootStacks.Equations.Arrows

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]

abbrev Scalars (T : Tree m) (r : ℕ) (R : Type) [CommRing R] :=
  (Option (Fin m) → rootsOfUnity r R) × (T.Node → rootsOfUnity r R)

namespace Scalars

def extend (a : Scalars T r R) : Index m → Rˣ :=
  Sum.elim (fun i => (a.1 i).val) fun D =>
    if h : D.val ∈ T.vertices then (a.2 (D.strand h)).val else 1

theorem extend_node (a : Scalars T r R) (V : T.Node) :
    extend a (.inr (Tree.cut V)) = (a.2 V).val := by
  simp only [extend,Sum.elim_inr,Tree.cut,dite_eq_left V.val.property]
  rfl

theorem power (a : Scalars T r R) (k : Index m) : extend a k ^ r = 1 := by
  rcases k with i|D
  · exact (mem_rootsOfUnity r _).mp (a.1 i).property
  simp only [extend,Sum.elim_inr]
  split
  next h => exact (mem_rootsOfUnity r _).mp (a.2 (D.strand h)).property
  next => exact one_pow _

theorem extend_mul (a b : Scalars T r R) (k : Index m) :
    extend (a*b) k = extend a k * extend b k := by
  rcases k with i|D
  · rfl
  simp only [extend,Sum.elim_inr]
  split
  next => rfl
  next => exact (one_mul _).symm

def push (φ : R →+* S) (a : Scalars T r R) : Scalars T r S :=
  (fun i => ⟨Units.map φ.toMonoidHom (a.1 i).val,(mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow,(mem_rootsOfUnity _ _).mp (a.1 i).property,map_one])⟩,
   fun V => ⟨Units.map φ.toMonoidHom (a.2 V).val,(mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow,(mem_rootsOfUnity _ _).mp (a.2 V).property,map_one])⟩)

end Scalars

namespace Slice

def act (a : Scalars T r R) (x : Slice T r R) : Slice T r R where
  shape := x.shape
  root V := (a.2 V).val.val * x.root V
  admissible := by
    have e (V : T.Node) : ((a.2 V).val.val * x.root V) ^ r = x.root V ^ r := by
      rw [mul_pow,(mem_rootsOfUnity' _ _).mp (a.2 V).property,one_mul]
    rw [funext e]
    exact x.admissible

instance : MulAction (Scalars T r R) (Slice T r R) where
  smul := act
  one_smul _ := ext rfl (funext fun _ => one_mul _)
  mul_smul _ _ _ := ext rfl (funext fun _ => mul_assoc _ _ _)

theorem base_smul (a : Scalars T r R) (x : Slice T r R) : (a • x).base = x.base := by
  refine Coarse.ext rfl (funext fun V => ?_)
  change ((a.2 V).val.val * x.root V) ^ r = x.root V ^ r
  rw [mul_pow,(mem_rootsOfUnity' _ _).mp (a.2 V).property,one_mul]

theorem section_smul (a : Scalars T r R) (x : Slice T r R) (k : Index m) :
    (a • x).sectionVal k = (Scalars.extend a k : R) * x.sectionVal k := by
  rcases k with i|D
  · exact (mul_zero _).symm
  simp only [sectionVal,Scalars.extend,Sum.elim_inr]
  split
  next => rfl
  next => exact (one_mul _).symm

theorem push_smul (φ : R →+* S) (a : Scalars T r R) (x : Slice T r R) :
    (a • x).push φ = Scalars.push φ a • x.push φ :=
  ext rfl (funext fun V => map_mul φ (a.2 V).val.val (x.root V))

variable [NeZero r] {x y : Slice T r R}

def arrow (a : Scalars T r R) (e : a • y = x) : Frame.Arrow x.frame y.frame where
  eq := by rw [← e]; exact (base_smul a y).symm
  scale := Scalars.extend a
  linear k := by rw [Scalars.power]; exact one_mul _
  sections k := by rw [← e]; exact (section_smul a y k).symm

theorem power (f : Frame.Arrow x.frame y.frame) (k : Index m) : f.scale k ^ r = 1 :=
  (one_mul _).symm.trans (f.linear k)

def scalars (f : Frame.Arrow x.frame y.frame) : Scalars T r R :=
  (fun i => ⟨f.scale (.inl i),(mem_rootsOfUnity _ _).mpr (power f _)⟩,
   fun V => ⟨f.scale (.inr (Tree.cut V)),(mem_rootsOfUnity _ _).mpr (power f _)⟩)

theorem scalars_smul (f : Frame.Arrow x.frame y.frame) : scalars f • y = x := by
  refine ext (congrArg Coarse.shape f.eq) (funext fun V => ?_)
  have e : (f.scale (.inr (Tree.cut V)) : R) * y.sectionVal (.inr (Tree.cut V)) =
      x.sectionVal (.inr (Tree.cut V)) := f.sections _
  rw [y.section_node,x.section_node] at e
  exact e

theorem extend_scalars (f : Frame.Arrow x.frame y.frame) (k : Index m) :
    Scalars.extend (scalars f) k = f.scale k := by
  rcases k with i|D
  · rfl
  simp only [Scalars.extend,Sum.elim_inr]
  split
  next => rfl
  next h =>
    have e : (f.scale (.inr D) : R) * y.sectionVal (.inr D) = x.sectionVal (.inr D) := f.sections _
    rw [y.section_outside D h,x.section_outside D h,mul_one] at e
    exact Units.ext e.symm

def quotientArrows (x y : Slice T r R) :
    Frame.Arrow x.frame y.frame ≃ {a : Scalars T r R // a • y = x} where
  toFun f := ⟨scalars f,scalars_smul f⟩
  invFun a := arrow a.val a.property
  left_inv f := Frame.Arrow.ext (extend_scalars f)
  right_inv a := Subtype.ext (Prod.ext rfl (funext fun V =>
    Subtype.ext (Scalars.extend_node a.val V)))

end Slice

end LeanK6.Divisibility.RootAlgebra
end
