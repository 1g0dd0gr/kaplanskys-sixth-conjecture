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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Atlas
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Conjugate
public import LeanK6.Moduli.Stacks.StackMaps.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter

variable {P Q : Presentation} {X : Space.{u,v}}
  {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

namespace Lift

def reverse {S T W : Affine} {a : Family X S} {b : Family X T}
    {p : Regular W T} {z : Regular W S} (R : Lift a b p z) : Lift b a z p where
  app w := inv (R.app w)
  natural φ w := R.right φ w

end Lift

namespace Choice

variable (a : Chart P X) (b : Chart Q X) {W : Affine}
    {p : Regular W P.U} {z : Regular W Q.U} (R : Lift b.atlas a.atlas p z)

def transfer (x y : W.Pt K) (r : P.R.Pt K)
    (h : P.s.app r = p.app x) (k : P.t.app r = p.app y) : Q.R.Pt K :=
  b.encode (R.conjugate (u:=x) (v:=y) (a.decode r h k))

theorem start (x y : W.Pt K) (r : P.R.Pt K)
    (h : P.s.app r = p.app x) (k : P.t.app r = p.app y) :
    Q.s.app (transfer a b R x y r h k) = z.app x := b.s _

theorem stop (x y : W.Pt K) (r : P.R.Pt K)
    (h : P.s.app r = p.app x) (k : P.t.app r = p.app y) :
    Q.t.app (transfer a b R x y r h k) = z.app y := b.t _

theorem transfer_push (φ : K →ₐ[ℂ] L) (x y : W.Pt K) (r : P.R.Pt K)
    (h : P.s.app r = p.app x) (k : P.t.app r = p.app y) :
    Affine.push φ (transfer a b R x y r h k) =
      transfer a b R (Affine.push φ x) (Affine.push φ y) (Affine.push φ r)
        (by rw [← P.s.push_app,h,p.push_app]) (by rw [← P.t.push_app,k,p.push_app]) := by
  rw [transfer,b.push_encode φ _ (z.push_app φ x) (z.push_app φ y),R.push,
    ← a.push_decode]
  rfl

theorem reverse_transfer (x y : W.Pt K) (r : P.R.Pt K)
    (h : P.s.app r = p.app x) (k : P.t.app r = p.app y) :
    transfer b a R.reverse x y (transfer a b R x y r h k) (start a b R x y r h k)
      (stop a b R x y r h k) = r := by
  simp only [transfer,b.decode_encode,Lift.conjugate,Lift.reverse,Category.assoc,
    IsIso.inv_hom_id_assoc,IsIso.inv_inv,IsIso.inv_hom_id,Category.comp_id,a.encode_decode]

theorem transfer_reverse (x y : W.Pt K) (r : Q.R.Pt K)
    (h : Q.s.app r = z.app x) (k : Q.t.app r = z.app y) :
    transfer a b R x y (transfer b a R.reverse x y r h k) (start b a R.reverse x y r h k)
      (stop b a R.reverse x y r h k) = r := by
  simp only [transfer,a.decode_encode,Lift.conjugate,Lift.reverse,Category.assoc,
    IsIso.hom_inv_id_assoc,IsIso.inv_inv,IsIso.hom_inv_id,Category.comp_id,b.encode_decode]

abbrev domain (P : Presentation) {W : Affine} (p : Regular W P.U) : Affine :=
  Affine.fiber (p.cross p) (P.s.pair P.t)

theorem incidence (w : (W.prod W).Pt K) (r : P.R.Pt K) :
    (p.cross p).app w = (P.s.pair P.t).app r ↔
      P.s.app r = p.app (Affine.left w) ∧ P.t.app r = p.app (Affine.right w) := by
  conv_lhs => rw [← Affine.pair_proj w]
  rw [Regular.cross_app,Regular.pair_app,eq_comm,Affine.pair_inj]

def arrowFamily : NaturalMap (domain P p) Q.R where
  app w :=
    let x := Affine.left (Affine.forget w)
    let r := Affine.right (Affine.forget w)
    let e := (incidence x r).mp (Affine.compatible w)
    transfer a b R (Affine.left x) (Affine.right x) r e.1 e.2
  push_app φ _ := transfer_push a b R φ _ _ _ _ _

theorem transfer_continuous {T : Type} [TopologicalSpace T]
    {x y : T → W.C} {r : T → P.R.C} (hx : Continuous x) (hy : Continuous y)
    (hr : Continuous r) (h : ∀ t, P.s.map (r t) = p.map (x t))
    (k : ∀ t, P.t.map (r t) = p.map (y t)) :
    Continuous fun t => transfer a b R (x t) (y t) (r t) (h t) (k t) := by
  let w (t : T) : (domain P p).C :=
    Affine.glue (Affine.pair (x t) (y t)) (r t) ((incidence _ _).mpr ⟨h t,k t⟩)
  have hw : Continuous w := Affine.continuous_glue
    ((Affine.homeo W W).symm.continuous.comp (hx.prodMk hy)) hr
      (fun t => (incidence _ _).mpr ⟨h t,k t⟩)
  have e : (fun t => transfer a b R (x t) (y t) (r t) (h t) (k t)) =
      (arrowFamily a b R).regular.map ∘ w :=
    funext fun t => ((arrowFamily a b R).regular_app (w t)).symm
  rw [e]
  exact (arrowFamily a b R).regular.continuous.comp hw

end Choice
end LeanK6.Divisibility.Algebraic.Fibered
end
