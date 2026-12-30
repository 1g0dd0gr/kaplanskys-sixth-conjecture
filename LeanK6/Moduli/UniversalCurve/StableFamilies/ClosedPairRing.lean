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

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Models.ClosedPair
open CategoryTheory CategoryTheory.Limits

universe u

variable {R A B P S : CommRingCat.{u}}

theorem factor (f : R ⟶ A) (hf : Function.Surjective f) (I : Ideal R)
    (h : RingHom.ker f.hom ≤ I) :
    ∃ a : A ⟶ CommRingCat.of (R ⧸ I), f ≫ a = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
  have k : RingHom.ker f.hom ≤ RingHom.ker (Ideal.Quotient.mk I) := by
    rwa [Ideal.mk_ker]
  let d := (⟨Ideal.Quotient.mk I,k⟩ :
    {g : R →+* R ⧸ I // RingHom.ker f.hom ≤ RingHom.ker g})
  exact ⟨CommRingCat.ofHom (f.hom.liftOfSurjective hf d),
    CommRingCat.hom_ext (f.hom.liftOfSurjective_comp hf d)⟩

variable {f : R ⟶ A} {g : R ⟶ B} {i : A ⟶ P} {j : B ⟶ P}
variable (h : IsPushout f g i j) (hf : Function.Surjective f) (hg : Function.Surjective g)

include h hf hg

theorem lift (u : A) (v : B) (e : i u = j v) :
    ∃ z : R, f z = u ∧ g z = v := by
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨y,rfl⟩ := hg v
  let I := RingHom.ker f.hom ⊔ RingHom.ker g.hom
  obtain ⟨a,ha⟩ := factor f hf I le_sup_left
  obtain ⟨b,hb⟩ := factor g hg I le_sup_right
  let d := h.desc a b (ha.trans hb.symm)
  have l : i ≫ d = a := h.inl_desc _ _ _
  have r : j ≫ d = b := h.inr_desc _ _ _
  have k : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
    have l' : f ≫ i ≫ d = CommRingCat.ofHom (Ideal.Quotient.mk I) := by rw [l,ha]
    have r' : g ≫ j ≫ d = CommRingCat.ofHom (Ideal.Quotient.mk I) := by rw [r,hb]
    exact (congrArg (fun m : R ⟶ CommRingCat.of (R ⧸ I) => m x) l').symm.trans
      ((congrArg d e).trans (congrArg (fun m : R ⟶ CommRingCat.of (R ⧸ I) => m y) r'))
  obtain ⟨u,hu,v,hv,w⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq.mp k)
  have hu' : f u = 0 := RingHom.mem_ker.mp hu
  have hv' : g v = 0 := RingHom.mem_ker.mp hv
  have a : x - u = y + v := by
    rw [sub_eq_iff_eq_add,add_assoc,add_comm v, w,add_comm,sub_add_cancel]
  exact ⟨x-u,by rw [map_sub,hu',sub_zero],by rw [a,map_add,hv',add_zero]⟩

theorem glue (agree : ∀ x y : R, f x = f y → g x = g y → x = y)
    (r : S ⟶ A) (s : S ⟶ B) (e : r ≫ i = s ≫ j) :
    ∃ k : S ⟶ R, k ≫ f = r ∧ k ≫ g = s := by
  have l (x : S) : ∃ z : R, f z = r x ∧ g z = s x :=
    lift h hf hg (r x) (s x) (congrArg (fun m : S ⟶ P => m x) e)
  choose k a b using l
  let t : S →+* R := {
    toFun := k
    map_zero' := agree _ _ (by rw [a,map_zero,map_zero]) (by rw [b,map_zero,map_zero])
    map_one' := agree _ _ (by rw [a,map_one,map_one]) (by rw [b,map_one,map_one])
    map_add' x y := agree _ _ (by rw [a,map_add,map_add,a,a]) (by rw [b,map_add,map_add,b,b])
    map_mul' x y := agree _ _ (by rw [a,map_mul,map_mul,a,a]) (by rw [b,map_mul,map_mul,b,b]) }
  exact ⟨CommRingCat.ofHom t,CommRingCat.hom_ext (RingHom.ext a),
    CommRingCat.hom_ext (RingHom.ext b)⟩

end LeanK6.Divisibility.RootAlgebra.Ratios.Models.ClosedPair
end
