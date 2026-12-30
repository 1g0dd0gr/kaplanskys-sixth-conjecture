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

public import LeanK6.LinkInvariants.BandMoves.Side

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

theorem early_late (t : L < R) (h₁ : h < m) (h₂ : m < k)
    (u : Lays L R F h m l r P) (v : Lays L R F m k l r Q) :
    Deform (box L R h k l r) (P ⊔ wires m k r r) (wires h m l l ⊔ Q) := by
  obtain ⟨_,p⟩ := layout t (h₁.trans h₂) F u.low v.high
  exact ((u.seq (.idle h₂ u.high u.high)).deform p.cut_last).trans
    (p.cut_first.deform ((Lays.idle h₁ u.low u.low).seq v))

theorem distant (i : Step C a b) (j : Step C c d) (w : Row C) :
    Relates (.play 1 i (w*c) ≫ₚ .play (b*w) j 1)
      (.play (a*w) j 1 ≫ₚ .play 1 i (w*d)) := by
  have h : (0:ℝ) < 1 := zero_lt_one
  have k : (1:ℝ) < 2 := by norm_num
  have t : (2:ℝ) < 3 := by norm_num
  obtain ⟨l,u⟩ := place h a
  obtain ⟨r,v⟩ := place h b
  obtain ⟨s,z⟩ := place k w
  obtain ⟨f,p⟩ := place t c
  obtain ⟨g,q⟩ := place t d
  obtain ⟨P₁,i₁⟩ := layout h h (.play 1 i 1) u v
  obtain ⟨P₂,i₂⟩ := layout h k (.play 1 i 1) u v
  obtain ⟨Q₁,j₁⟩ := layout t h (.play 1 j 1) p q
  obtain ⟨Q₂,j₂⟩ := layout t k (.play 1 j 1) p q
  have a₁ := early_late h h k i₁ i₂
  have a₂ := early_late t h k j₁ j₂
  have ys := (z.safe z).draw (h.trans k)
  have together := (a₁.pad ys (box_join u.inside v.inside z.inside z.inside ⟨h,k⟩)).merge
    a₂.symm (box_join (u.join z ⟨h,k⟩).inside (v.join z ⟨h,k⟩).inside p.inside q.inside
      ⟨h.trans k,t⟩)
  have l₁ := (i₁.right (z.join p ⟨k,t⟩) h (k.trans t))
  have l₂ := j₂.left (v.join z ⟨h,k⟩) (h.trans k) t
  have r₁ := j₁.left (u.join z ⟨h,k⟩) (h.trans k) t
  have r₂ := i₂.right (z.join q ⟨k,t⟩) h (k.trans t)
  rw [wires_append _ _ rfl] at l₂ r₁
  simp only [List.append_assoc] at l₂ r₁
  rw [wires_append _ _ rfl] at l₁ r₂
  have e : Lays 0 3 (.play 1 i (w*c) ≫ₚ .play (b*w) j 1) 0 2 (l ++ s ++ f) (r ++ s ++ g)
      (P₁ ⊔ wires 1 2 r r ⊔ wires 0 2 s s ⊔ (wires 0 1 f f ⊔ Q₂)) := by
    rw [vertical_cut s h k]
    simpa only [List.append_assoc,sup_assoc,sup_left_comm,sup_comm] using! l₁.seq l₂
  have e' : Lays 0 3 (.play (a*w) j 1 ≫ₚ .play 1 i (w*d)) 0 2 (l ++ s ++ f) (r ++ s ++ g)
      (wires 0 1 l l ⊔ P₂ ⊔ wires 0 2 s s ⊔ (Q₁ ⊔ wires 1 2 g g)) := by
    rw [vertical_cut s h k]
    simpa only [List.append_assoc,sup_assoc,sup_left_comm,sup_comm] using! r₁.seq r₂
  exact ⟨_,_,_,_,_,_,_,_,(h.trans k).trans t,e,e',together⟩

end LeanK6.Divisibility.Bands
end

