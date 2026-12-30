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

public import LeanK6.LinkInvariants.Limits.Polygon

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.LinkLimit
open Slabs Refinement LinkApprox Framing Spatial LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open LinkPosition

variable {B : Type*} {p : MeshState C n}

def renumber (e : B ≃ C) (p : MeshState C n) : MeshState B n := (p.1 ∘ e,p.2 ∘ e)

omit [NeZero n] in
theorem continuous_renumber (e : B ≃ C) : Continuous (renumber (n:=n) e) := by
  unfold renumber
  fun_prop

theorem renumber_ok (e : B ≃ C) (a : Admissible p) : Admissible (renumber e p) := by
  refine ⟨a.count,?_,fun _ => a.framed _⟩
  intro i j s t m
  obtain ⟨g,q⟩ := a.embedded (e i) (e j) s t m
  exact ⟨e.injective g,q⟩

theorem renumber_finer (e : B ≃ C) (a : Admissible p) (r : xyRegular p.1) :
    Finer (cycle C n) (xCoord p.1) (yCoord p.1) (zCoord p.1)
      (cycle B n) (xCoord (renumber e p).1) (yCoord (renumber e p).1) (zCoord (renumber e p).1)
      (e.prodCongr (Equiv.refl _)) := by
  have j := (regular_tilted (p:=p) r a.count).edges
  refine ⟨centered a.count j a.embedded,
    centered a.count (fun _ => j _) (renumber_ok e a).embedded,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,?_⟩
  intro t _ v
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := (e.prodCongr (Equiv.refl (Fin n))).surjective v
    exact ⟨w,h,rfl⟩
  rintro ⟨w,h,rfl⟩
  exact h

variable [Finite C] [Finite B] {col : C → D} {d : FramedLink D}

theorem renumber_read (e : B ≃ C) (a : Admissible p) (r : xyRegular p.1) (col : C → D) :
    Reads (renumber e p) (col ∘ e) (read p r a.count col) := by
  have h : Directed (renumber e p) := fun _ => (r.projected a.count _).direction
  apply (renumber_finer e a r).reads a (renumber_ok e a) r h rfl
  intro c
  have m : credit (cycle B n) (yCoord (renumber e p).1) (e.prodCongr (Equiv.refl (Fin n)))
      (offsets n (countTurns p.1 p.2)) =
      (fun w : Vertex B n => offsets n (countTurns p.1 p.2) (e w.1,w.2)) := by
    funext i
    have g := cycle_noShort B a.count
    simp only [credit,Equiv.apply_eq_iff_eq]
    cases j : up (cycle B n) (yCoord (renumber e p).1) i <;>
      simp [companion,j,g.step i,(g.pred i).symm] <;> rfl
  rw [m]
  exact FramingMotion.offsets_sum (n:=n) (countTurns p.1 p.2) (e c)

theorem renumber_reads (e : B ≃ C) (a : Admissible p) (h : Reads p col d) :
    Reads (renumber e p) (col ∘ e) d := by
  obtain ⟨d',u⟩ := all_determined (renumber_ok e a) (col ∘ e)
  obtain ⟨q,⟨⟨g,v⟩,w⟩,r⟩ := regular_near ((a.eventually.and h.near).and
    (((continuous_renumber e).tendsto p).eventually u.near))
  have m := w.unique (renumber_read e g r col) a.count
  rwa [← (m.trans (v.eq r a.count))]

theorem Calculates.relabel {f g : C → ℝ → E3} (h : Calculates f g col d) (e : B ≃ C) :
    Calculates (f ∘ e) (g ∘ e) (col ∘ e) d :=
  Filter.Eventually.mono h fun _ r => ⟨renumber_ok e r.1,renumber_reads e r.1 r.2⟩

end LeanK6.Divisibility.LinkLimit
end

