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

public import LeanK6.LinkInvariants.BandMoves.Arrive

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

variable {n : ℕ} {d₀ : Fin n → End C} {X Y : Fin n → Loc} {ε : Bool} {i j : Fin n}
    {e : C}

theorem Safe.proper (g : Safe L R (rowOf d₀ X) (rowOf d₀ Y)) (a : h < k) :
    Proper (box L R h k (rowOf d₀ X) (rowOf d₀ Y))
      (node true h k d₀ X Y) (node false h k d₀ X Y) (fun i => (d₀ i).1) := by
  refine ⟨g.clear a true,g.clear a false,?_⟩
  intro p
  change (box L R h k (rowOf d₀ X) (rowOf d₀ Y) p).holds (seen true h k d₀ X Y p) (seen false h k d₀ X Y p)
  unfold box
  split
  · split
    · rename_i b
      rw [seen_bottom a b,seen_bottom a b]
      exact (g.bottom _).holds true
    rename_i b
    split
    · rename_i c
      rw [seen_top a c,seen_top a c]
      exact (g.top _).holds false
    rename_i c
    split
    · exact fun _ => ⟨seen_middle b c,seen_middle b c⟩
    rename_i out
    have w {ε : Bool} {e : C} (v : seen ε h k d₀ X Y p e) : False := by
      obtain ⟨l,r⟩ := (g.seen_inside a v).2
      exact out ⟨l.lt_of_ne (Ne.symm b),r.lt_of_ne c⟩
    exact ⟨fun _ => w,fun _ => w⟩
  rename_i out
  exact ⟨fun _ v => out (g.seen_inside a v).1,fun _ v => out (g.seen_inside a v).1⟩

theorem zip_rows (d : Fin n → End C) (u v : Fin n → Loc) :
    (rowOf d u).zip (rowOf d v) = List.ofFn (fun i => ((d i,u i),(d i,v i))) := by
  apply List.ext_getElem
  · simp [rowOf]
  intro i e a
  simp [rowOf]

theorem wires_rows (h k : ℝ) (d : Fin n → End C) (u v : Fin n → Loc) :
    wires h k (rowOf d u) (rowOf d v) =
    drawing (node true h k d u v) (node false h k d u v) (fun i => (d i).1) := by
  funext c x z
  apply propext
  simp only [wires,zip_rows,List.mem_ofFn,drawing]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,k⟩
    refine ⟨i,?_⟩
    cases e : (d i).2 <;> simpa [oriented,node,e] using k
  rintro ⟨i,k⟩
  refine ⟨_,⟨i,rfl⟩,?_⟩
  cases e : (d i).2 <;> simpa [oriented,node,e] using k

variable [TopologicalSpace I] {H K : I → ℝ} {U V : I → Fin n → Loc}

theorem node_cont (a : Continuous H) (b : Continuous K) (u : ∀ i, Continuous (fun t => U t i))
    (v : ∀ i, Continuous (fun t => V t i)) (ε : Bool) (i : Fin n) :
    Continuous fun t => node ε (H t) (K t) d₀ (U t) (V t) i := by
  by_cases h : (d₀ i).2 = ε
  · simp only [node,ite_eq_left h];exact continuous_lift a (u i)
  simp only [node,ite_eq_right h];exact continuous_lift b (v i)

theorem strip (a : Continuous H) (b : Continuous K) (w : ∀ i, H i < K i)
    (u : ∀ i, Continuous (fun t => U t i)) (v : ∀ i, Continuous (fun t => V t i))
    (g : ∀ t, Safe L R (rowOf d₀ (U t)) (rowOf d₀ (V t))) :
    Film (fun t => box L R (H t) (K t) (rowOf d₀ (U t)) (rowOf d₀ (V t)))
      (fun t => wires (H t) (K t) (rowOf d₀ (U t)) (rowOf d₀ (V t))) :=
  ⟨Fin n,inferInstance,_,_,_,node_cont a b u v true,node_cont a b u v false,
    fun t => ⟨(g t).proper (w t),wires_rows ..⟩⟩

end LeanK6.Divisibility.Bands
end

