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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRoot
public import LeanK6.Moduli.RootStacks.Equations.Normalize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

structure Framed (m r : ℕ) (S : Site) where
  tree : Moduli.Tree m
  value : Frame tree r S.unop

namespace Framed

instance groupoid : Groupoid.{0} (Framed m r S) where
  Hom x y := Frame.Transport x.value y.value
  id x := Frame.Transport.id x.value
  comp := Frame.Transport.join
  inv := Frame.Transport.inverse
  id_comp := Frame.Transport.id_join
  comp_id := Frame.Transport.join_id
  assoc := Frame.Transport.assoc
  inv_comp := Frame.Transport.inv_join
  comp_inv := Frame.Transport.join_inv

def pull (x : Framed m r S) (f : T ⟶ S) : Framed m r T :=
  ⟨x.tree,x.value.push f.unop.hom.toRingHom⟩

variable {x y z : Framed m r S}

def res (f : T ⟶ S) (a : x ⟶ y) : x.pull f ⟶ y.pull f :=
  Frame.Transport.push f.unop.hom a

omit [NeZero r] in
@[simp] theorem res_id (f : T ⟶ S) (x : Framed m r S) : res f (𝟙 x) = 𝟙 (x.pull f) :=
  Frame.Transport.push_id _ _

omit [NeZero r] in
@[simp] theorem res_comp (f : T ⟶ S) (a : x ⟶ y) (b : y ⟶ z) :
    res f (a ≫ b) = res f a ≫ res f b :=
  Frame.Transport.push_join _ _ _

omit [NeZero r] in
@[simp] theorem res_refl (a : x ⟶ y) : res (𝟙 S) a = a :=
  Frame.Transport.push_refl a

omit [NeZero r] in
@[simp] theorem res_chain (f : T ⟶ S) (g : U ⟶ T) (a : x ⟶ y) :
    res g (res f a) = res (g ≫ f) a :=
  Frame.Transport.push_comp _ _ a

omit [NeZero r] in
@[simp] theorem res_inv (f : T ⟶ S) (a : x ⟶ y) : res f (inv a) = inv (res f a) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← res_comp,IsIso.hom_inv_id,res_id]

def scale (a : x ⟶ y) (k : Moduli.Index m) : S.unopˣ := a.scale k

omit [NeZero r] in
@[ext] theorem hom_ext {a b : x ⟶ y} (e : ∀ k, scale a k = scale b k) : a = b :=
  Frame.Transport.ext e

omit [NeZero r] in
@[simp] theorem scale_comp (a : x ⟶ y) (b : y ⟶ z) (k : Moduli.Index m) :
    scale (a ≫ b) k = scale a k * scale b k := rfl

omit [NeZero r] in
@[simp] theorem scale_eqToHom (e : x = y) (k : Moduli.Index m) :
    scale (eqToHom e) k = 1 := by subst y; rfl

omit [NeZero r] in
@[simp] theorem scale_push (a : x ⟶ y) (f : T ⟶ S) (k : Moduli.Index m) :
    scale (res f a) k = Units.map f.unop.hom.toMonoidHom (scale a k) := rfl

end Framed

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
