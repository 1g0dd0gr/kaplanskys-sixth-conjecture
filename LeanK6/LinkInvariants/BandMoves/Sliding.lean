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

public import LeanK6.LinkInvariants.BandMoves.Strip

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

theorem Safe.draw (u : Safe L R l r) (e : h < k) :
    Draws (box L R h k l r) (wires h k l r) := by
  obtain ⟨n,i,x,y,rfl,rfl⟩ := rows_of_tags u.tags_eq
  exact ⟨_,inferInstance,_,_,_,u.proper e,wires_rows ..⟩

variable [TopologicalSpace I] {H K S : I → ℝ}

@[fun_prop] theorem cont_mix [NormedAddCommGroup J] [NormedSpace ℝ J]
    (p q : J) (s : Continuous S) : Continuous (fun i => blend p q (S i)) := by
  unfold blend
  fun_prop

theorem move_strip (e : tags l = tags r) (u : tags l = tags f) (v : tags r = tags g)
    (a : Continuous H) (b : Continuous K) (s : Continuous S) (w : ∀ t, H t < K t)
    (p : ∀ t, Safe L R (mix (S t) l f) (mix (S t) r g)) :
    Film (fun t => box L R (H t) (K t) (mix (S t) l f) (mix (S t) r g))
      (fun t => wires (H t) (K t) (mix (S t) l f) (mix (S t) r g)) := by
  obtain ⟨n,d,x,y,rfl,rfl⟩ := rows_of_tags e
  obtain ⟨x',rfl⟩ := row_of_tags (u.symm.trans (tags_rowOf _ _))
  obtain ⟨y',rfl⟩ := row_of_tags (v.symm.trans (tags_rowOf _ _))
  simp only [mix_row] at p ⊢
  exact strip a b w (fun i => cont_mix (x i) (x' i) s)
    (fun i => cont_mix (y i) (y' i) s) p

theorem deform_strip (p : Placed L R c l) (q : Placed L R c r)
    (u : Placed L R c f) (v : Placed L R c g) (b : m ∈ Ioo h k) (d : t ∈ Ioo h k) :
    Deform (box L R h k l r)
      (wires h m l f ⊔ wires m k f r) (wires h t l g ⊔ wires t k g r) := by
  let S := fun i : unitInterval => (i:ℝ)
  have cs : Continuous S := continuous_subtypeVal
  have cm := cont_mix m t cs
  have it (i : unitInterval) : blend m t (S i) ∈ Ioo h k := blend_in b d i.2
  have e := u.colors.trans v.colors.symm
  have wf := move_strip (p.colors.trans u.colors.symm) rfl e
    (continuous_const (y:=h)) cm cs (fun i => (it i).1) (L:=L) (R:=R)
    (fun i => (p.mix_in p i.2).safe (u.mix_in v i.2))
  have wg := move_strip (u.colors.trans q.colors.symm) e rfl
    cm (continuous_const (y:=k)) cs (fun i => (it i).2) (L:=L) (R:=R)
    (fun i => (u.mix_in v i.2).safe (q.mix_in q i.2))
  simp only [mix_self] at wf wg
  exact (wf.merge wg (Z:=fun _ => box L R h k l r)
    (fun i => box_stack (it i).1 (it i).2 (u.mix_in v i.2).order.matches)).deform
    (by simp [S,(mix_ends e).1]) (by simp [S,(mix_ends e).2])

end LeanK6.Divisibility.Bands
end

