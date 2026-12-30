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

public import LeanK6.LinkInvariants.LinkGeometry.Relabel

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

def Starts (f : ℝ → E3) (s : ℝ) (v : E3) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), f (s+r) = f s + (r*q) • v

def StraightOut (f : C → ℝ → E3) : Prop := ∀ c t, ∃ v, Starts (f c) t v

def marks (f : C → ℝ → E3) (col : C → D) (d : D) (x v : E3) : Prop :=
  ∃ c t, col c = d ∧ f c t = x ∧ Starts (f c) t v

variable {f : C → ℝ → E3} {g : B → ℝ → E3}
    {col : C → D} {paint : B → D} {φ : ℝ → ℝ}

theorem move_up (u : Continuous φ) (p : ∀ t, ∀ᶠ r in 𝓝[>] (0:ℝ), φ t < φ (t+r)) :
    StrictMono φ := by
  intro x y h
  obtain ⟨z,m,q⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.le) u.continuousOn
  have grow (z : ℝ) (l : z ∈ Ico x y) : ∃ a ∈ Icc x y, φ z < φ a := by
    obtain ⟨r,e,g,d⟩ := ((p z).and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < y-z from
      Ioo_mem_nhdsGT (sub_pos.mpr l.2))).exists
    exact ⟨_,⟨l.1.trans (le_add_of_nonneg_right (le_of_lt g)),
      by exact le_of_lt (by linarith [show r < y-z from d])⟩,e⟩
  rcases m.2.eq_or_lt with a|a
  · subst z
    obtain ⟨w,r,k⟩ := grow x ⟨le_rfl,h⟩
    exact k.trans_le (q r)
  obtain ⟨w,r,k⟩ := grow z ⟨m.1,a⟩
  exact (k.not_ge (q r)).elim

theorem growth {c : C} {d : B} (h : Core g)
    (a : StraightOut f) (e : marks f col = marks g paint)
    (p : Continuous φ) (w : ∀ t, f c t = g d (φ t)) :
    StrictMono φ ∧ col c = paint d := by
  have b (t : ℝ) : col c = paint d ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), φ t < φ (t+r) := by
    obtain ⟨v,i⟩ := a c t
    have m : marks g paint (col c) (f c t) v := e ▸ (show marks f col (col c) (f c t) v from
      ⟨c,t,rfl,rfl,i⟩)
    obtain ⟨j,s,l,u,y⟩ := m
    obtain ⟨rfl,k,rfl⟩ := h.emb _ _ _ _ (u.trans (w t))
    refine ⟨l.symm,?_⟩
    obtain ⟨P,z,x,r,q⟩ := h.local_order j (φ t)
    obtain ⟨α,hα,m⟩ := i
    obtain ⟨β,hβ,n⟩ := y
    let K := α/β
    have hk : 0 < K := div_pos hα hβ
    have o : Tendsto (fun r => r*K) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).mul_const K
      filter_upwards [self_mem_nhdsWithin] with y d
      exact mul_pos d hk
    have e (a : ℝ) : Tendsto (fun r => a+r) (𝓝[>] (0:ℝ)) (𝓝 a) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_right nhdsWithin_le_nhds).const_add a
    have b := (p.tendsto t).comp (e t)
    have d := (e (φ t)).comp o
    have U := isOpen_Ioo.eventually_mem r
    filter_upwards [m,o.eventually n,b.eventually U,d.eventually U,self_mem_nhdsWithin]
      with y r z f' g' o'
    rw [add_right_comm (φ t),periodic_add_int (h.per _) _ k,periodic_add_int (h.per _) _ k,
      mul_assoc,show K*β = α from div_mul_cancel₀ _ hβ.ne'] at z
    rw [w,w] at r
    have u := q.injOn f' g' (congrArg P (r.trans z.symm))
    exact lt_of_lt_of_eq (lt_add_of_pos_right (φ t) (mul_pos o' hk)) u.symm
  exact ⟨move_up p (fun t => (b t).2),(b 0).1⟩

end LeanK6.Divisibility.Geometry
end

