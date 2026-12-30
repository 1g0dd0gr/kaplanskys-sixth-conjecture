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

public import LeanK6.LinkInvariants.LinkGeometry.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Geometry
open LinkApprox LinkLimit SphericalLinks Framing Regularization LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical ContDiff RealInnerProductSpace
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J : Type*} {l : Filter I} {k : Filter J}
    {C D B : Type} {S : Stereo} {L M : C1Link C E3}

variable {f : C → ℝ → E3} {g : B → ℝ → E3}
    {col : C → D} {paint : B → D}

structure OrientedMatch (f : C → ℝ → E3) (g : B → ℝ → E3) (col : C → D) (paint : B → D) where
  components : C ≃ B
  clock : C → ℝ → ℝ
  continuous : ∀ c, Continuous (clock c)
  order : ∀ c, StrictMono (clock c)
  degree : ∀ c t, clock c (t+1) = clock c t + 1
  colors : ∀ c, col c = paint (components c)
  positions : ∀ c t, f c t = g (components c) (clock c t)

theorem covers (e : marks f col = marks g paint) (w : StraightOut f) (c : C) (t : ℝ) :
    ∃ d s, f c t = g d s := by
  obtain ⟨v,u⟩ := w c t
  have m : marks f col (col c) (f c t) v := ⟨c,t,rfl,rfl,u⟩
  rw [e] at m
  obtain ⟨d,s,_,r,_⟩ := m
  exact ⟨d,s,r.symm⟩

variable [Finite B]

theorem oriented (a : Core f) (b : Core g) (w : StraightOut f) (v : StraightOut g)
    (e : marks f col = marks g paint) : Nonempty (OrientedMatch f g col paint) := by
  choose α φ p q using fun c => lifts b (a.cont c) (covers e w c)
  have y (c : C) := growth b w e (p c) (q c)
  have z (c : C) := degree_one a b (p c) (y c).1 (q c)
  have i : Injective α := by
    intro c d h
    obtain ⟨s,k,u⟩ := arc_range (p c) (z c) (φ d 0)
    exact (a.emb c d s 0 (by rw [q c,q d,h,u,periodic_add_int (b.per _)] )).1
  have r : Surjective α := by
    intro d
    obtain ⟨c,t,o⟩ := covers e.symm v d 0
    exact ⟨c,(b.emb _ _ _ _ ((q c t).symm.trans o.symm)).1⟩
  exact ⟨Equiv.ofBijective α ⟨i,r⟩,φ,p,fun c => (y c).1,z,fun c => (y c).2,q⟩

variable [Finite C]

theorem OrientedMatch.eq (m : OrientedMatch f g col paint) (b : Core g) (S : Stereo) :
    meaning S f col = meaning S g paint := by
  have u := (b.relabel m.components).meaning_retime m.continuous m.order m.degree S col
  rw [← show f = (fun c => g (m.components c) ∘ m.clock c) from
    funext (fun c => funext (m.positions c))] at u
  exact u.symm.trans (meaning_relabel m.components (fun _ => rfl)
    (fun c => (m.colors c).symm) S)

theorem marked_eq (a : Core f) (b : Core g) (w : StraightOut f) (v : StraightOut g)
    (e : marks f col = marks g paint) (S : Stereo) :
    meaning S f col = meaning S g paint :=
  (oriented a b w v e).some.eq b S

end LeanK6.Divisibility.Geometry
end

