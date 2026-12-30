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

public import LeanK6.Moduli.RootStacks.Equations.SewCoarse
public import LeanK6.Moduli.MarkedSpheres.Marked
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchGauge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Orbifold

structure Focus (n m : ℕ) where
  π : Fin n → Fin m
  area : Fin n → Prop
  order : ∀ {i j}, area i → area j → π i ≠ π j → sign (π i) (π j) = sign i j

namespace Focus
variable {p : Focus n m} {A B : Distance n}

structure Visible (p : Focus n m) (A : Distance n) : Prop where
  left : p.area A.a
  right : p.area A.b
  ne : p.π A.a ≠ p.π A.b

def project (v : p.Visible A) : Distance m := ⟨_,_,v.ne⟩

variable [NeZero r] {z : Stable n r} {x : Stable m r}

def Aligned (p : Focus n m) (z : Stable n r) (x : Stable m r) : Prop :=
  ∀ {i k j}, p.area i → p.area k → p.area j → p.π i ≠ p.π j →
    z.val i k j = x.val (p.π i) (p.π k) (p.π j)

def Balanced (p : Focus n m) (h : Gauge n r) (g : Gauge m r) (c : Phase r) : Prop :=
  ∀ {A : Distance n} (e : p.Visible A), A.factor h = c * (project e).factor g

theorem orientation (r : ℕ) [NeZero r] (e : p.Visible A) :
    orientationRoot r (p.π A.a) (p.π A.b) = orientationRoot r A.a A.b := by
  exact congrArg (fun w : ℂ => (IsAlgClosed.exists_pow_nat_eq w (NeZero.pos r)).choose)
    (by rw [p.order e.left e.right e.ne])

omit [NeZero r] in
theorem Aligned.rate (h : p.Aligned z x) {a b i j : Fin n}
    (ha : p.area a) (hb : p.area b) (hi : p.area i) (hj : p.area j)
    (ab : p.π a ≠ p.π b) (ne : p.π i ≠ p.π a)
    (v : x.val (p.π a) (p.π i) (p.π b) ≠ OnePoint.infty)
    (u : x.val (p.π i) (p.π j) (p.π a) ≠ OnePoint.infty) :
    rootRate z a b i j = rootRate x (p.π a) (p.π b) (p.π i) (p.π j) := by
  have e := h ha hi hb ab
  have d := h hi hj ha ne
  rw [rate_product (fun q => ne (congrArg p.π q)) (e ▸ v) (d ▸ u),e,d,rate_product ne v u]

theorem Aligned.ratio (h : p.Aligned z x) (a : p.Visible A) (b : p.Visible B)
    (s : (project a).Inside (project b) (forget x)) :
    A.quotientRoot B z = (project a).quotientRoot (project b) x := by
  change _ = orientationRoot r (p.π A.a) (p.π A.b) / orientationRoot r (p.π B.a) (p.π B.b) *
    rootRate x (p.π B.a) (p.π B.b) (p.π A.a) (p.π A.b)
  rw [Distance.quotientRoot,orientation r a,orientation r b]
  rcases s.reduction with ⟨ne,v,u⟩|⟨ne,v,u⟩
  · rw [h.rate b.left b.right a.left a.right b.ne ne v u]
  rw [rate_flip,rate_flip x,h.rate b.right b.left a.left a.right b.ne.symm ne v u]

end Focus

def outer (J : Join t s n a) : Focus n t where
  π := J.out
  area _ := True
  order _ _ ne := sign_out J (fun b => ne (J.out_same b.1 b.2))

def inner (J : Join t s n a) : Focus n s where
  π := J.into
  area i := i ∈ run n a s
  order hi hj _ := sign_into J hi hj

variable [NeZero r]

theorem outer_aligned (J : Join t s n a) (x : Stable t r) (y : Stable s r) :
    (outer J).Aligned (J.graft x y) x := by
  intro i k j _ _ _ ne
  rw [J.graft_val,Join.ratio,ite_eq_right (show ¬ (i ∈ run n a s ∧ j ∈ run n a s)
    from fun b => ne (J.out_same b.1 b.2))]
  rfl

theorem inner_aligned (J : Join t s n a) (x : Stable t r) (y : Stable s r) :
    (inner J).Aligned (J.graft x y) y := by
  intro i k j hi hk hj _
  rw [J.graft_val,Join.ratio,ite_eq_left ⟨hi,hj⟩,ite_eq_left (show k ∈ run n a s from hk)]
  rfl

theorem outer_balanced (J : Join t s n a) (g : Gauge t r) (u : Gauge s r) :
    (outer J).Balanced (graftGauge J g u) g 1 := by
  intro A e
  change graftPhase _ _ _ _ _ = _
  rw [graftPhase,ite_eq_right (show ¬ (A.a ∈ run n a s ∧ A.b ∈ run n a s)
    from fun b => e.ne (J.out_same b.1 b.2)),one_mul]
  rfl

theorem inner_balanced (J : Join t s n a) (g : Gauge t r) (u : Gauge s r) :
    (inner J).Balanced (graftGauge J g u) u (g.val ⟨a,J.mark⟩ ⟨a,J.mark⟩)⁻¹ := by
  intro A e
  change graftPhase _ _ _ _ _ = _
  rw [graftPhase,ite_eq_left ⟨e.left,e.right⟩,ite_eq_right A.ne]
  rfl

end Sew

end LeanK6.Divisibility.RootAlgebra
end
