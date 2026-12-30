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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Cover
public import LeanK6.Moduli.Stacks.EtaleCharts.Branch
public import LeanK6.Moduli.Stacks.EtaleCharts.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Topology Filter
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


namespace Tag

variable {ι : Type}

theorem along {A : Orbifold.Atlas} {f : A.Obj → ι} (near : IsLocallyConstant f)
    (jump : ∀ {x y : A.Obj}, (x ⟶ y) → f x = f y) {x y : A.Obj}
    (q : A.vertex x ⟶ A.vertex y) : f x = f y := by
  refine A.induction (fun {s t} _ => f (A.point s) = f (A.point t)) ?_ (@jump)
    (fun _ _ u v => u.trans v) q
  intro a b p
  obtain ⟨w,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have eq := (near.comp_continuous w.continuous).apply_eq_of_preconnectedSpace 0 1
  change f (w 0) = f (w 1) at eq
  rw [w.source,w.target] at eq
  exact eq

variable {A D : Presentation} {f : (A.U.prod D.U).C → ι}

theorem constant (near : IsLocallyConstant f)
    (jump : ∀ (g : A.R.C) (h : D.R.C),
      f (Affine.pair (A.s.map g) (D.s.map h)) = f (Affine.pair (A.t.map g) (D.t.map h)))
    (ca : ∀ x y : A.Obj, Nonempty (A.atlas.vertex x ⟶ A.atlas.vertex y))
    (cd : ∀ x y : D.Obj, Nonempty (D.atlas.vertex x ⟶ D.atlas.vertex y))
    (x y : (A.U.prod D.U).C) : f x = f y := by
  let e := (Affine.homeo A.U D.U).symm
  let u (m : A.Obj) := e (A.point m,Affine.right x)
  let v (n : D.Obj) := e (Affine.left y,D.point n)
  have l : IsLocallyConstant (f ∘ u) :=
    near.comp_continuous (e.continuous.comp (A.point.continuous.prodMk continuous_const))
  have r : IsLocallyConstant (f ∘ v) :=
    near.comp_continuous (e.continuous.comp (continuous_const.prodMk D.point.continuous))
  have a : ∀ {m n : A.Obj}, (m ⟶ n) → (f ∘ u) m = (f ∘ u) n := by
    intro m n p
    have t := jump (A.raw p) (D.identity (Affine.right x))
    have h : D.s.map (D.identity (Affine.right x)) = Affine.right x := D.rule.se _
    have k : D.t.map (D.identity (Affine.right x)) = Affine.right x := D.rule.te _
    rw [A.raw_s p,A.raw_t p,h,k] at t
    exact t
  have b : ∀ {m n : D.Obj}, (m ⟶ n) → (f ∘ v) m = (f ∘ v) n := by
    intro m n p
    have t := jump (A.identity (Affine.left y)) (D.raw p)
    have h : A.s.map (A.identity (Affine.left y)) = Affine.left y := A.rule.se _
    have k : A.t.map (A.identity (Affine.left y)) = Affine.left y := A.rule.te _
    rw [D.raw_s p,D.raw_t p,h,k] at t
    exact t
  have ta := along (A := A.atlas) l a
    (ca (A.point.symm (Affine.left x)) (A.point.symm (Affine.left y))).some
  have td := along (A := D.atlas) r b
    (cd (D.point.symm (Affine.right x)) (D.point.symm (Affine.right y))).some
  have eq : f (Affine.pair (Affine.left x) (Affine.right x)) =
      f (Affine.pair (Affine.left y) (Affine.right y)) := ta.trans td
  rwa [Affine.pair_proj,Affine.pair_proj] at eq

end Tag

end LeanK6.Divisibility.Algebraic.Fibered
end

