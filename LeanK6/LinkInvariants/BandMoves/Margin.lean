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

public import LeanK6.LinkInvariants.BandMoves.Animate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Bands
open Strands LinkApprox Movies Set
open Braiding (Row strand cells)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D I J : Type} {a b c d : Row C} {s t u v L R h k m x y z : ℝ}
   {p q w : E3}

variable {l r f g : Lineup C} {P Q : Pattern C} {i j : End C} {u v : Loc} {b₀ : Bool}

variable {F : Raw C a b} {G : Raw C b c} {e : Step C a b}

theorem in_half : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num

theorem Placed.first_part (u : Placed L R a l) (w : Gentle f) (q : Within L R f)
    (b : tags f = cells a) : Placed L R a (mix (1/2) l f) := by
  have k := u.colors.trans b.symm
  exact ⟨(tags_mix k _).trans u.colors,u.inside.mix_in q k (Ioo_subset_Icc_self in_half),
    rising_between k (.inl ⟨u.order,w⟩) in_half⟩

theorem Placed.last_part (u : Placed L R a r) (w : Gentle g) (q : Within L R g)
    (b : tags g = cells a) : Placed L R a (mix (1/2) g r) := by
  have k := b.trans u.colors.symm
  exact ⟨(tags_mix k _).trans b,q.mix_in u.inside k (Ioo_subset_Icc_self in_half),
    rising_between k (.inr ⟨w,u.order⟩) in_half⟩

theorem Lays.cut_first (u : Lays L R F h k l r P) :
    Lays L R (.idle a ≫ₚ F) h k l r P := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at u
    obtain ⟨a,x,y,rfl⟩ := u
    have w := x.mix_in y (Ioo_subset_Icc_self in_half)
    have t := blend_strict a in_half
    rw [divide_wires (x.colors.trans y.colors.symm) h k in_half]
    exact .seq (.idle t.1 x w) (.idle t.2 w y)
  | play =>
    rw [Lays] at u
    obtain ⟨x,y,m,f,g,p,q,rfl⟩ := u
    have t := blend_strict p.1 in_half
    have w := x.first_part q.usable.1.1 q.usable.1.2 q.colors.1
    rw [divide_wires (x.colors.trans q.colors.1.symm) h m in_half,sup_assoc]
    exact .seq (.idle t.1 x w) (.play w y ⟨t.2,p.2⟩ q)
  | seq _ _ ih _ =>
    rw [Lays] at u
    obtain ⟨_,_,_,_,v,r,rfl⟩ := u
    have k := ih v
    rw [Lays] at k
    obtain ⟨_,_,_,_,x,y,rfl⟩ := k
    rw [sup_assoc]
    exact .seq x (.seq y r)

theorem Lays.cut_last (u : Lays L R F h k l r P) :
    Lays L R (F ≫ₚ .idle b) h k l r P := by
  induction F generalizing h k l r P with
  | idle =>
    rw [Lays] at u
    obtain ⟨a,x,y,rfl⟩ := u
    have w := x.mix_in y (Ioo_subset_Icc_self in_half)
    have t := blend_strict a in_half
    rw [divide_wires (x.colors.trans y.colors.symm) h k in_half]
    exact .seq (.idle t.1 x w) (.idle t.2 w y)
  | play =>
    rw [Lays] at u
    obtain ⟨x,y,m,f,g,p,q,rfl⟩ := u
    have t := blend_strict p.2 in_half
    have w := y.last_part q.usable.2.1 q.usable.2.2 q.colors.2
    rw [divide_wires (q.colors.2.trans y.colors.symm) m k in_half,← sup_assoc]
    exact .seq (.play x w ⟨p.1,t.1⟩ q) (.idle t.2 w y)
  | seq _ _ _ ih =>
    rw [Lays] at u
    obtain ⟨_,_,_,_,v,r,rfl⟩ := u
    have k := ih r
    rw [Lays] at k
    obtain ⟨_,_,_,_,x,y,rfl⟩ := k
    rw [← sup_assoc]
    exact .seq (.seq v x) y

theorem Lays.collar (p : Lays L R F h k l r P)
    (q : Lays L R ((.idle a ≫ₚ F) ≫ₚ .idle b) h k l r Q) :
    Deform (box L R h k l r) P Q := p.cut_first.cut_last.deform q

theorem Lays.join {t : Row C} {H : Raw C c t}
    (p : Lays L R ((F ≫ₚ G) ≫ₚ H) h k l r P) :
    Lays L R (F ≫ₚ G ≫ₚ H) h k l r P := by
  rw [Lays] at p
  obtain ⟨_,_,_,_,x,y,rfl⟩ := p
  rw [Lays] at x
  obtain ⟨_,_,_,_,u,v,rfl⟩ := x
  rw [sup_assoc]
  exact .seq u (.seq v y)

end LeanK6.Divisibility.Bands
end

