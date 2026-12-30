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

public import LeanK6.LinkInvariants.Regularization.Height

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Regularization
open LeanK6.Divisibility.LinkApprox LeanK6.Divisibility.Framing
open LeanK6.Divisibility.Spatial LeanK6.Divisibility.LinkPosition Set Function Filter Topology

variable {C : Type*} {n : ℕ} [NeZero n] {v : C → Fin n → E3} {ε : ℝ}
  {p : Vertex C n} {e : Event (Vertex C n)}

theorem previous (p : Vertex C n) : (cycle C n).symm p = (p.1,p.2 - 1) := by
  apply (cycle C n).injective
  rw [Equiv.apply_symm_apply, cycle_apply, sub_add_cancel]

theorem incoming_coord (v : C → Fin n → E3) (p : Vertex C n) :
    incoming v p = yCoord v p - yCoord v ((cycle C n).symm p) := by
  rw [previous]
  simp [incoming, edgeVector, yCoord]

theorem outgoing_coord (v : C → Fin n → E3) (p : Vertex C n) :
    outgoing v p = yCoord v (cycle C n p) - yCoord v p := rfl

theorem above_prev :
    Above (cycle C n) (yCoord v) ((cycle C n).symm p) (yCoord v p) ↔ incoming v p < 0 := by
  rw [Above, Equiv.apply_symm_apply, incoming_coord, sub_neg]
  simp

theorem above_self :
    Above (cycle C n) (yCoord v) p (yCoord v p) ↔ 0 < outgoing v p := by
  rw [Above, outgoing_coord, sub_pos]
  simp

theorem below_prev :
    Below (cycle C n) (yCoord v) ((cycle C n).symm p) (yCoord v p) ↔ 0 < incoming v p := by
  rw [Below, Equiv.apply_symm_apply, incoming_coord, sub_pos]
  simp

theorem below_self :
    Below (cycle C n) (yCoord v) p (yCoord v p) ↔ outgoing v p < 0 := by
  rw [Below, outgoing_coord, sub_neg]
  simp

def moveSigns (v : C → Fin n → E3) : Move (Vertex C n) → Prop
  | .birth p _ _ => incoming v p < 0 ∧ 0 < outgoing v p
  | .death p _ _ => 0 < incoming v p ∧ outgoing v p < 0
  | .pass p _ _ => 0 < incoming v p * outgoing v p
  | .cross .. => True

theorem signs (hv : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) e) :
    moveSigns v e.move := by
  have h := hv.action
  generalize e.move = m at h ⊢
  cases h with
  | birth p i j yt inc hi hj =>
    rw [← yt] at hi hj
    rcases inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨above_prev.mp hi,above_self.mp hj⟩
    · exact ⟨above_prev.mp hj,above_self.mp hi⟩
  | death p i j yt inc hi hj =>
    rw [← yt] at hi hj
    rcases inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨below_prev.mp hi,below_self.mp hj⟩
    · exact ⟨below_prev.mp hj,below_self.mp hi⟩
  | pass p i j yt inc hi hj =>
    rw [← yt] at hi hj
    rcases inc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact mul_pos (below_prev.mp hi) (above_self.mp hj)
    · exact mul_pos_of_neg_of_neg (above_prev.mp hj) (below_self.mp hi)
  | cross => trivial

def movedLevel (v : C → Fin n → E3) (ε : ℝ) (e : Event (Vertex C n)) : ℝ :=
  match e.move.vertex with
  | some p => markHeight v ε p
  | none => e.height

theorem at_vertex (hv : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) e)
    (he : e.move.vertex = some p) : yCoord v p = e.height := by
  have h := hv.action
  generalize e.move = m at h he
  cases h with
  | birth w _ _ yt | death w _ _ yt | pass w _ _ yt =>
    have hw : w = p := Option.some.inj he
    exact hw ▸ yt
  | cross => contradiction

theorem movedLevel_limit (hv : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) e) :
    Tendsto (fun ε => movedLevel v ε e) (𝓝[>] (0 : ℝ)) (𝓝 e.height) := by
  cases hm : e.move.vertex with
  | none =>
    simp only [movedLevel,hm]
    exact tendsto_const_nhds
  | some p =>
    simp only [movedLevel,hm]
    rw [← at_vertex hv hm]
    exact mark_limit v p

theorem increasing_limit {es : List (Event (Vertex C n))}
    (hv : ∀ e ∈ es, Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) e)
    (hs : es.Pairwise (fun e f => e.height < f.height)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), es.Pairwise (fun e f => movedLevel v ε e < movedLevel v ε f) := by
  induction es with
  | nil => exact Eventually.of_forall fun _ => .nil
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.pairwise_cons.mp hs
    have ht := movedLevel_limit (hv e (.head _))
    have hv' (f) (hf : f ∈ es) := hv f (.tail _ hf)
    have hh : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ f ∈ es, movedLevel v ε e < movedLevel v ε f :=
      es.finite_toSet.eventually_all.mpr fun f hf =>
        ht.eventually_lt (movedLevel_limit (hv' f hf)) (he f hf)
    filter_upwards [hh, ih hv' hs] with ε h₁ h₂
    exact List.pairwise_cons.mpr ⟨h₁,h₂⟩

def Shape (v : C → Fin n → E3) (ε : ℝ) : Move (Vertex C n) → Prop
  | .birth p _ _ => deriv (height v ε p.1) (markTime v ε p) = 0 ∧
    0 < deriv (deriv (height v ε p.1)) (markTime v ε p)
  | .death p _ _ => deriv (height v ε p.1) (markTime v ε p) = 0 ∧
    deriv (deriv (height v ε p.1)) (markTime v ε p) < 0
  | .pass p _ _ => deriv (height v ε p.1) (markTime v ε p) ≠ 0
  | .cross .. => True

theorem mark_second (v : C → Fin n → E3) (he : Width ε) (p : Vertex C n) :
    deriv (deriv (height v ε p.1)) (markTime v ε p) = curvatureY v ε p := by
  obtain ⟨h₁,h₂⟩ := mark_slot v he p
  have hd := (second_height v he (i := p.1) (t := markTime v ε p)
    (by rw [h₂]; exact marker_lt _ he.1 _)).deriv
  rwa [h₁] at hd

theorem shape (q : Polygon v) (he : Width ε)
    (hv : Valid (cycle C n) (xCoord v) (yCoord v) (zCoord v) e) : Shape v ε e.move := by
  have hs := signs hv
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hp := he.1
  generalize e.move = m at hs ⊢
  cases m with
  | birth p _ _ =>
    obtain ⟨ha,hb⟩ := hs
    rw [Shape, mark_critical q he, mark_second v he, curvatureY]
    exact ⟨mul_neg_of_neg_of_pos ha hb,
      mul_pos hn (mul_pos (by positivity) (sub_pos.mpr (ha.trans hb)))⟩
  | death p _ _ =>
    obtain ⟨ha,hb⟩ := hs
    rw [Shape, mark_critical q he, mark_second v he, curvatureY]
    exact ⟨mul_neg_of_pos_of_neg ha hb,
      mul_neg_of_pos_of_neg hn (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hb.trans ha)))⟩
  | pass p _ _ =>
    intro hx
    exact (mark_critical q he p |>.mp hx : incoming v p * outgoing v p < 0).not_ge
      (le_of_lt hs)
  | cross => trivial

variable [Finite C]

structure OrderedSweep (v : C → Fin n → E3) (ε : ℝ) (es : List (Event (Vertex C n))) : Prop
    extends Rounding v ε where
  sweep : Sweep polygon es
  increasing : es.Pairwise (fun e f => movedLevel v ε e < movedLevel v ε f)

variable {es : List (Event (Vertex C n))}

theorem eventually_ordered (q : Polygon v) (T : Sweep q es) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), OrderedSweep v ε es := by
  filter_upwards [eventually_rounding q, increasing_limit T.trace.sound T.trace.increasing]
    with ε hr hi
  exact ⟨hr,T,hi⟩

namespace OrderedSweep

variable (o : OrderedSweep v ε es)

include o

theorem shape_of_mem (he : e ∈ es) : Shape v ε e.move :=
  shape o.polygon o.toRounding.width (o.sweep.trace.sound e he)

theorem mark (he : e ∈ es) (hv : e.move.vertex = some p) :
    movedLevel v ε e = height v ε p.1 (markTime v ε p) ∧ Shape v ε e.move := by
  refine ⟨?_,o.shape_of_mem he⟩
  simp only [movedLevel,hv,height_at_mark v o.toRounding.width]

theorem eq_of_level {f : Event (Vertex C n)} (he : e ∈ es) (hf : f ∈ es)
    (hl : movedLevel v ε e = movedLevel v ε f) : e = f := by
  let R (a b) := movedLevel v ε a ≠ movedLevel v ε b
  have : Std.Symm R := ⟨fun _ _ h => Ne.symm h⟩
  have h : es.Pairwise R := o.increasing.imp fun lt => lt.ne
  by_contra ne
  exact h.forall he hf ne hl

theorem critical_event {i : C} {t : ℝ} (hc : deriv (height v ε i) t = 0) :
    ∃! e, e ∈ es ∧ e.move.vertex = some (hub n i t) ∧ movedLevel v ε e = height v ε i t := by
  obtain ⟨e,⟨he,_,hv⟩,_⟩ :=
    o.sweep.trace.vertex o.polygon.regular o.polygon.short (hub n i t)
  have hl := (o.toRounding.critical_unique hc).2.1
  have hx : movedLevel v ε e = height v ε i t := by simp only [movedLevel,hv,hl]
  exact ⟨e,⟨he,hv,hx⟩,fun f hf => o.eq_of_level hf.1 he (hf.2.2.trans hx.symm)⟩

theorem critical_distinct {i j : C} {s t : ℝ} (hi : deriv (height v ε i) s = 0)
    (hj : deriv (height v ε j) t = 0) (hd : Distinct i j s t) :
    height v ε i s ≠ height v ε j t := by
  intro he
  obtain ⟨e,⟨he₁,hv₁,hl₁⟩,_⟩ := o.critical_event hi
  obtain ⟨f,⟨he₂,hv₂,hl₂⟩,_⟩ := o.critical_event hj
  obtain rfl := o.eq_of_level he₁ he₂ (hl₁.trans (he.trans hl₂.symm))
  have hv := Option.some.inj (hv₁.symm.trans hv₂)
  apply hd
  apply o.toRounding.embedded i j s t
  change arc v (hub n i s) ε (offset n s) = arc v (hub n j t) ε (offset n t)
  rw [((critical_iff o.polygon o.toRounding.width i s).mp hi).2,
    ((critical_iff o.polygon o.toRounding.width j t).mp hj).2,hv]

theorem critical_not_crossing {i j k : C} {s t u : ℝ}
    (hi : deriv (height v ε i) s = 0)
    (hc : Crossing (fun j => curve (v j) ε) j k t u) :
    height v ε i s ≠ height v ε j t := by
  intro h
  obtain ⟨e,⟨he,hv,hl⟩,_⟩ := o.critical_event hi
  obtain ⟨f,⟨hf,ht,a,b,over,hm,_⟩,_⟩ := o.toRounding.crossing_event o.sweep hc
  have hf' : movedLevel v ε f = height v ε j t := by
    simp only [movedLevel,hm,Move.vertex]
    exact ht
  obtain rfl := o.eq_of_level he hf (hl.trans (h.trans hf'.symm))
  rw [hm] at hv
  contradiction

end OrderedSweep

end LeanK6.Divisibility.Regularization
