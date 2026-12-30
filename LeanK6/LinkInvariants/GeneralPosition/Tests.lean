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
public import LeanK6.LinkInvariants.GeneralPosition.Determinacy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

abbrev Site (V : Type*) := V ⊕ Pairing V

def siteHeight (x y : V → ℝ) : Site V → ℝ
  | .inl i => y i
  | .inr p => p.level x y

def Matched (x y X Y : V → ℝ) (t u : ℝ) : Prop :=
  ∃ a : Site V, siteHeight x y a = t ∧ siteHeight X Y a = u

structure Signs (σ : Equiv.Perm V) (x y z X Y Z : V → ℝ) : Prop where
  noShort : NoShort σ
  source : Regular x y
  target : Regular X Y
  height : ∀ a b, siteHeight x y a < siteHeight x y b → siteHeight X Y a < siteHeight X Y b
  slope : ∀ i j, edgeSlope σ x y i < edgeSlope σ x y j → edgeSlope σ X Y i < edgeSlope σ X Y j
  position : ∀ a i j, LeftOf σ x y (siteHeight x y a) i j → LeftOf σ X Y (siteHeight X Y a) i j
  depth : ∀ a i j, LeftOf σ z y (siteHeight x y a) i j → LeftOf σ Z Y (siteHeight X Y a) i j

variable {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ} {i j k l : V} {t t' u u' : ℝ}

theorem EdgeEq.eval (h : EdgeEq i j k l) (x : V → ℝ) (ne : y i ≠ y j) (t : ℝ) :
    xAt x y i j t = xAt x y k l t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact (xAt_symm x y _ _ t ne).symm

theorem Pairing.Same.level_eq {p q : Pairing V} (a : p.Same q) (r : Regular x y) :
    p.level x y = q.level x y := by
  apply (r.meet_iff q _).mp
  have e := r.meet p
  rcases a with ⟨h,k⟩|⟨h,k⟩
  · rw [← h.eval x (r.inj.ne p.ab),← k.eval x (r.inj.ne p.cd),e]
  · rw [← h.eval x (r.inj.ne p.ab),← k.eval x (r.inj.ne p.cd),e]

theorem Matched.vertex (x y X Y : V → ℝ) (v : V) : Matched x y X Y (y v) (Y v) :=
  ⟨.inl v,rfl,rfl⟩

theorem Matched.pair (x y X Y : V → ℝ) (p : Pairing V) :
    Matched x y X Y (p.level x y) (p.level X Y) :=
  ⟨.inr p,rfl,rfl⟩

theorem Matched.unique (a : Matched x y X Y t u) (b : Matched x y X Y t u')
    (r : Regular x y) (R : Regular X Y) : u = u' := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,e,rfl⟩ := b
  cases p with
  | inl i =>
    cases q with
    | inl j => exact congrArg Y (r.inj e).symm
    | inr q => exact (r.vertex q i e).elim
  | inr p =>
    cases q with
    | inl j => exact (r.vertex p j e.symm).elim
    | inr q => exact (r.unique p q e.symm).level_eq R

namespace Signs

variable (S : Signs σ x y z X Y Z)
include S

theorem lt (a : Matched x y X Y t u) (b : Matched x y X Y t' u') (h : t < t') : u < u' := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  exact S.height p q h

theorem lt_iff (a : Matched x y X Y t u) (b : Matched x y X Y t' u') : t < t' ↔ u < u' := by
  refine ⟨S.lt a b,fun h => ?_⟩
  rcases lt_trichotomy t t' with le|rfl|le
  · exact le
  · exact (h.ne (a.unique b S.source S.target)).elim
  · exact (lt_asymm h (S.lt b a le)).elim

theorem left (a : Matched x y X Y t u) (h : LeftOf σ x y t i j) : LeftOf σ X Y u i j := by
  obtain ⟨p,rfl,rfl⟩ := a
  exact S.position p i j h

theorem zlt (a : Matched x y X Y t u) (h : LeftOf σ z y t i j) : LeftOf σ Z Y u i j := by
  obtain ⟨p,rfl,rfl⟩ := a
  exact S.depth p i j h

theorem up_eq : up σ y = up σ Y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [up,decide_eq_true_eq]
  exact S.lt_iff (.vertex _ _ _ _ _) (.vertex _ _ _ _ _)

theorem below (a : Matched x y X Y t u) (i : V) : Below σ y i t ↔ Below σ Y i u :=
  or_congr (S.lt_iff (.vertex _ _ _ _ i) a) (S.lt_iff (.vertex _ _ _ _ (σ i)) a)

theorem above (a : Matched x y X Y t u) (i : V) : Above σ y i t ↔ Above σ Y i u :=
  or_congr (S.lt_iff a (.vertex _ _ _ _ i)) (S.lt_iff a (.vertex _ _ _ _ (σ i)))

theorem active (a : Matched x y X Y t u) (i : V) : Active σ y i t ↔ Active σ Y i u := by
  rw [active_iff,active_iff,S.below a,S.above a]

theorem hit (a : Matched x y X Y t u) (H : Hit σ x y i j t) : Hit σ X Y i j u := by
  have rel : Matched x y X Y t ((H.pairing S.source S.noShort).level X Y) :=
    ⟨.inr _,(H.level S.source S.noShort).symm,rfl⟩
  refine ⟨H.ne,(S.active a i).mp H.first,(S.active a j).mp H.second,?_⟩
  rw [a.unique rel S.source S.target]
  exact S.target.meet (H.pairing S.source S.noShort)

theorem old_hit (H : Hit σ X Y i j u) :
    ∃ t, Matched x y X Y t u ∧ Hit σ x y i j t := by
  let p := H.pairing S.target S.noShort
  have rel : Matched x y X Y (p.level x y) u :=
    ⟨.inr p,rfl,(H.level S.target S.noShort).symm⟩
  exact ⟨_,rel,H.ne,(S.active rel i).mpr H.first,(S.active rel j).mpr H.second,S.source.meet p⟩

theorem old_critical (a : Critical σ X Y u) :
    ∃ t, Matched x y X Y t u ∧ Critical σ x y t := by
  rcases a with ⟨v,rfl⟩|⟨i,j,H⟩
  · exact ⟨y v,.vertex _ _ _ _ v,.inl ⟨v,rfl⟩⟩
  · obtain ⟨t,b,h⟩ := S.old_hit H
    exact ⟨t,b,.inr ⟨_,_,h⟩⟩

theorem zlt_iff (D : DepthSeparated σ x y z) (a : Matched x y X Y t u)
    (H : Hit σ x y i j t) :
    edgeAt σ z y i t < edgeAt σ z y j t ↔ edgeAt σ Z Y i u < edgeAt σ Z Y j u := by
  refine ⟨fun h => S.zlt a h,fun h => ?_⟩
  rcases lt_or_gt_of_ne (D i j t H) with e|e
  · exact e
  · exact (lt_asymm h (S.zlt a e)).elim

theorem separated (D : DepthSeparated σ x y z) : DepthSeparated σ X Y Z := by
  intro i j u H
  obtain ⟨t,a,h⟩ := S.old_hit H
  rcases lt_or_gt_of_ne (D i j t h) with e|e
  · exact (show edgeAt σ Z Y i u < edgeAt σ Z Y j u from S.zlt a e).ne
  · exact (show edgeAt σ Z Y j u < edgeAt σ Z Y i u from S.zlt a e).ne'

theorem spatial (D : InteriorsDisjoint σ x y z) : InteriorsDisjoint σ X Y Z :=
  (S.separated D.depth).disjoint S.target S.noShort

end Signs

end LeanK6.Divisibility.LinkPosition
end

