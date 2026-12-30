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

public import LeanK6.Moduli.UniversalCurve.Clutching.RelativeWeld

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Clutch
open LeanK6.PeriodMaps.Spheres Moduli.Grafted
open Universal

variable {t s n a : ℕ} {J : Join t s n a}
variable {x : Data t S.unop} {y : Data s S.unop} {z : Data n S.unop}

namespace Weld
variable (w : Weld J x y z)

open Data.Moving

theorem product_local {P : Sieve S} (h : P ∈ etaleTopology S)
    (p : Data.Curve x) (q : Data.Curve y)
    (e : ∀ {T : Site} (f : T ⟶ S), P f →
      ProductZero J (baseChange x f.unop.hom.toRingHom p) (baseChange y f.unop.hom.toRingHom q)) :
    ProductZero J p q := by
  obtain ⟨u,rfl⟩ := Quotient.exists_rep p
  obtain ⟨v,rfl⟩ := Quotient.exists_rep q
  apply (product_iff u v).mpr
  intro i j g b c k
  apply Frame.Transport.unique_scalar h
  intro T f hf
  let r := f.unop.hom.toRingHom
  have t := (product_iff (u.push r) (v.push r)).mp (e f hf) g k
  rw [← push_marked,← push_marked] at t
  change r _ = r 0
  simpa only [minor,Data.Moving.push,map_mul,map_sub,map_zero] using t

def Image (J : Join t s n a) (p : AffineFiber (S:=S) x) (q : AffineFiber (S:=S) y) : Prop :=
  ∀ {T : Site} (f : T ⟶ S)
    (b : Data.Curve (imageOf x f)) (c : Data.Curve (imageOf y f)),
    transport f p = embed (S:=T) (imageOf x f) b →
    transport f q = embed (S:=T) (imageOf y f) c → ProductZero J b c

theorem image_on_plots (u : AffineFiber (S:=S) z) :
    Image J (w.firstMap.map u) (w.secondMap.map u) := by
  intro T f b c l r
  apply product_local (available_cover (transport f u))
  intro U g h
  let W := w.push (g ≫ f).unop.hom.toRingHom
  let a := present (transport f u) g h
  have e : transport (g ≫ f) u = embed (S:=U) (imageOf z (g ≫ f)) a :=
    (transport_comp f g u).symm.trans (display _ _ _)
  have m : baseChange (imageOf x f) g.unop.hom.toRingHom b = W.select_left.contract a :=
    (embed (S:=U) _).injective ((transport_embed g b).symm.trans
      ((congrArg (transport g) l.symm).trans
        ((transport_comp f g _).trans (w.firstMap.map_local e))))
  have n : baseChange (imageOf y f) g.unop.hom.toRingHom c = W.select_right.contract a :=
    (embed (S:=U) _).injective ((transport_embed g c).symm.trans
      ((congrArg (transport g) r.symm).trans
        ((transport_comp f g _).trans (w.secondMap.map_local e))))
  rw [m,n]
  exact (W.resolve a).property

abbrev ClosedProduct (J : Join t s n a) {S : Site} (x : Data t S.unop) (y : Data s S.unop) :=
  {c : AffineFiber (S:=S) x × AffineFiber (S:=S) y // Image J c.1 c.2}

def paired (u : AffineFiber (S:=S) z) : ClosedProduct J x y :=
  ⟨(w.firstMap.map u,w.secondMap.map u),w.image_on_plots u⟩

variable (p : AffineFiber (S:=S) x) (q : AffineFiber (S:=S) y) (e : Image J p q)

include e

def preimage (f : T ⟶ S) (h : (available p ⊓ available q : Sieve S) f) :
    Data.Curve (imageOf z f) :=
  (w.push f.unop.hom.toRingHom).pairing.symm
    ⟨(present p f h.1,present q f h.2),e f _ _ (display _ _ _) (display _ _ _)⟩

theorem preimage_spec (f : T ⟶ S) (h : (available p ⊓ available q : Sieve S) f) :
    w.firstMap.eval f (w.preimage p q e f h) = present p f h.1 ∧
    w.secondMap.eval f (w.preimage p q e f h) = present q f h.2 := by
  have l := (w.push f.unop.hom.toRingHom).pairing.apply_symm_apply
    ⟨(present p f h.1,present q f h.2),e f _ _ (display _ _ _) (display _ _ _)⟩
  exact ⟨congrArg (fun x => x.val.1) l,congrArg (fun x => x.val.2) l⟩

def preimages : Local z (available p ⊓ available q) where
  app f h := w.preimage p q e f h
  change f h g := by
    apply (w.push (g ≫ f).unop.hom.toRingHom).recover
    · exact (w.firstMap.natural _ _ _).symm.trans
        ((congrArg (baseChange _ _) (w.preimage_spec p q e f h).1).trans
          ((present_change p f h.1 g).trans (w.preimage_spec p q e (g ≫ f) _).1.symm))
    · exact (w.secondMap.natural _ _ _).symm.trans
        ((congrArg (baseChange _ _) (w.preimage_spec p q e f h).2).trans
          ((present_change q f h.2 g).trans (w.preimage_spec p q e (g ≫ f) _).2.symm))

theorem lift_pair : ∃! u : AffineFiber (S:=S) z, w.firstMap.map u = p ∧ w.secondMap.map u = q := by
  have h := etaleTopology.intersection_covering (available_cover p) (available_cover q)
  let u := (w.preimages p q e).descend h
  have a : w.firstMap.map u = p := by
    apply Universal.unique h
    intro T f hf
    exact (w.firstMap.map_local ((w.preimages p q e).restrict_descend h f hf)).trans
      ((congrArg (embed (S:=T) _) (w.preimage_spec p q e f hf).1).trans (display p f hf.1).symm)
  have b : w.secondMap.map u = q := by
    apply Universal.unique h
    intro T f hf
    exact (w.secondMap.map_local ((w.preimages p q e).restrict_descend h f hf)).trans
      ((congrArg (embed (S:=T) _) (w.preimage_spec p q e f hf).2).trans (display q f hf.2).symm)
  exact ⟨u,⟨a,b⟩,fun v g => w.relative_recover (g.1.trans a.symm) (g.2.trans b.symm)⟩

omit e

def closedEquiv : AffineFiber (S:=S) z ≃ ClosedProduct J x y :=
  Equiv.ofBijective w.paired ⟨by
    intro p q h
    exact w.relative_recover (congrArg (fun c => c.val.1) h) (congrArg (fun c => c.val.2) h),
    by
      rintro ⟨⟨b,c⟩,h⟩
      obtain ⟨u,⟨l,r⟩,_⟩ := w.lift_pair b c h
      exact ⟨u,Subtype.ext (Prod.ext l r)⟩⟩

end Weld
end Clutch

end LeanK6.Divisibility.RootAlgebra.Ratios
end
