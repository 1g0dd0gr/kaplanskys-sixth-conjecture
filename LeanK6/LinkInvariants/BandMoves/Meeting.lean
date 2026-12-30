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

public import LeanK6.LinkInvariants.BandMoves.Rails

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

theorem cap_move (i j : End C) (n : z ≠ 0) {a b : ℝ}
    (m : a ∈ Ioo (-3:ℝ) 3) (w : b ∈ Ioo (-3:ℝ) 3) (t : Tick) :
    EndCap (Movies.flip i) i j z
      (vary (fork (Movies.flip i) i j z a a b) (fork (Movies.flip i) i j z b b a) t) ∧
    Mates (vary (fork (Movies.flip i) i j z a a b) (fork (Movies.flip i) i j z b b a) t)
      (vary (singletonRow j b) (singletonRow j a) t) := by
  have p := blend_in m w t.2
  have q := blend_in w m t.2
  have v := cap_mates i j n (blend a b t) (blend b a t)
  simp only [vary,fork,singletonRow,mix_cons,mix_nil,blend_level]
  refine ⟨⟨⟨_,_,rfl⟩,?_,v.ready.1⟩,v⟩
  simpa [Within] using And.intro p q

theorem cup_move (i j : End C) (n : z ≠ 0) {a b : ℝ}
    (m : a ∈ Ioo (-3:ℝ) 3) (w : b ∈ Ioo (-3:ℝ) 3) (t : Tick) :
    EndCap i (Movies.flip i) j z
      (vary (fork i (Movies.flip i) j z a a b) (fork i (Movies.flip i) j z b b a) t) ∧
    Mates (vary (singletonRow j b) (singletonRow j a) t)
      (vary (fork i (Movies.flip i) j z a a b) (fork i (Movies.flip i) j z b b a) t) := by
  have p := blend_in m w t.2
  have q := blend_in w m t.2
  have v := cup_mates i j n (blend a b t) (blend b a t)
  simp only [vary,fork,singletonRow,mix_cons,mix_nil,blend_level]
  refine ⟨⟨⟨_,_,rfl⟩,?_,v.ready.2⟩,v⟩
  simpa [Within] using And.intro p q

def four (A B C' D E F G H : Lineup C) : Pattern C :=
  (wires 0 1 A B ⊔ wires 1 2 C' D) ⊔ (wires 2 3 E F ⊔ wires 3 4 G H)

theorem four_move {A B C' D E F G H U V W X Y Z : Lineup C}
    (w : Shift 0 1 A B A U) (x : Shift 1 2 C' D V W)
    (y : Shift 2 3 E F X Y) (z : Shift 3 4 G H Z H)
    (a : ∀ t : Tick, Mates (vary B U t) (vary C' V t))
    (b : ∀ t : Tick, Mates (vary D W t) (vary E X t))
    (c : ∀ t : Tick, Mates (vary F Y t) (vary G Z t)) :
    Deform (box (-3) 3 0 4 A H) (four A B C' D E F G H) (four A U V W X Y Z H) := by
  have i : (1:ℝ) ∈ Ioo 0 2 := by norm_num
  have j : (3:ℝ) ∈ Ioo 2 4 := by norm_num
  have k : (2:ℝ) ∈ Ioo 0 4 := by norm_num
  exact ((Transition.merge w x i i a).merge (Transition.merge y z j j c) k k b).deform

theorem solo (i : End C) (x : ℝ) (h : x ∈ Ioo (-3:ℝ) 3) :
    Placed (-3) 3 (pin i) (singletonRow i x) :=
  ⟨rfl,by simpa [Within,singletonRow] using h,by simp [Rising,singletonRow]⟩

theorem block_order (i : End C) (j : End C) (z : ℝ) :
    Placed (-3) 3 (pin i * pin j) [(i,-2,z),(j,2,z)] :=
  ⟨rfl,by norm_num [Within],by norm_num [Rising]⟩

end LeanK6.Divisibility.Bands
end

