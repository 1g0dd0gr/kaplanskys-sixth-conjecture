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

public import LeanK6.LinkInvariants.BandMoves.One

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

variable {P Q : Pattern C} {i j : End C} {u v : Loc} {r : E3}

theorem Run.draw (a : Run p q) (i : End C) :
    Draws (zone i p q) (oriented i p q) :=
  (run_film (I:=Unit) (P:=fun _ => p) (Q:=fun _ => q) i
    continuous_const continuous_const fun _ => a).atTime ()

theorem Run.bend (a : Run p q) (b : Inner r) (k : r 2 ∈ Ioo (p 2) (q 2)) (i : End C) :
    Deform (zone i p q) (oriented i p r ⊔ oriented i r q) (oriented i p q) := by
  let m := blend p q (1/2)
  have w : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  have h : Inner m ∧ m 2 ∈ Ioo (p 2) (q 2) := a.inside w
  let H := fun t : unitInterval => blend r m t
  have e : Continuous H := by unfold H blend;fun_prop
  have f (t : unitInterval) : Inner (H t) := b.blend_in h.1 t.2
  have g (t : unitInterval) : H t 2 ∈ Ioo (p 2) (q 2) := blend_in k h.2 t.2
  have u := run_film (P:=fun _ => p) i continuous_const e
    (fun t => Run.first a.start (f t) (g t).1)
  have v := run_film (Q:=fun _ => q) i e continuous_const
    (fun t => Run.last (f t) a.finish (g t).2)
  apply (u.merge v (Z:=fun _ => zone i p q) fun t => zone_join i (f t) (g t)).deform
  · simp [H]
  · simpa only [H,m,Set.Icc.coe_one,blend_one] using (divide_oriented i p q w).symm

def Route (p q : E3) : List E3 → Prop
  | [] => p 2 < q 2
  | r :: l => p 2 < r 2 ∧ Inner r ∧ Route r q l

def arc (i : End C) (p q : E3) : List E3 → Pattern C
  | [] => oriented i p q
  | r :: l => oriented i p r ⊔ arc i r q l

variable {l : List E3}

theorem Route.higher (u : Route p q l) : p 2 < q 2 := by
  induction l generalizing p with
  | nil => exact u
  | cons r l ih => exact u.1.trans (ih u.2.2)

theorem Route.shrink (u : Route p q l) (v : Run p q) (i : End C) :
    Deform (zone i p q) (arc i p q l) (oriented i p q) := by
  induction l generalizing p with
  | nil => exact (v.draw i).refl
  | cons r l ih =>
    rw [Route] at u
    have k : r 2 ∈ Ioo (p 2) (q 2) := ⟨u.1,u.2.2.higher⟩
    have f := Run.first v.start u.2.1 k.1
    have g := Run.last u.2.1 v.finish k.2
    exact ((f.draw i).refl.merge (ih u.2.2 g) (zone_join i u.2.1 k)).trans (v.bend u.2.1 k i)

theorem Route.fold {j : List E3} (u : Route p r l) (v : Route r q j)
    (x : Frame p) (y : Frame q) (m : Inner r) (i : End C) :
    Deform (zone i p q) (arc i p r l ⊔ arc i r q j) (oriented i p r ⊔ oriented i r q) :=
  (u.shrink (.first x m u.higher) i).merge (v.shrink (.last m y v.higher) i)
    (zone_join i m ⟨u.higher,v.higher⟩)

theorem reverse_oriented (i : End C) (p q : E3) :
    oriented (Movies.flip i) p q = oriented i q p := by
  rcases i with ⟨d,_|_⟩ <;> rfl

end LeanK6.Divisibility.Bands
end

