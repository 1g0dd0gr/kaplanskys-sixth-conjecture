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
public import LeanK6.SphereIntegrality.NormDeformations.Cut
public import LeanK6.SphereIntegrality.NormDeformations.Window

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Matrix Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 5700
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
variable {K : Type} [NontriviallyNormedField K] {n : ℕ} {a b P l m h u v θ : ℝ}

theorem Cong.neg (h : Cong P u v) : Cong P (-u) (-v) := by
  simpa only [zero_sub] using (Cong.refl P 0).sub h

theorem unwind_abs (hp : 0 < P) (r : Fin n → ℝ) (x y : ℝ) :
    |unwind hp r y - unwind hp r x| < P := by
  have hx := toIcoMod_mem_Ico hp (gap_exists hp r).choose x
  have hy := toIcoMod_mem_Ico hp (gap_exists hp r).choose y
  unfold unwind
  exact abs_lt.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩

def NearCost (n : ℕ) (P a θ l u v h m : ℝ) : Prop :=
  m ≤ Real.exp (h+l) ∧ (Real.exp (h-a-P-1) < m →
    ∃ d : ℝ, Cong P d (v-u) ∧ |d| < margin n P ∧ m ≤ Real.exp (h+θ*l-d))

def Opens (hp : 0 < P) (r : Fin n → ℝ) (x y : ℝ) : Prop :=
  ∀ d, Cong P d (y-x) → |d| < margin n P → unwind hp r y - unwind hp r x = d

theorem Opens.first (hp : 0 < P) (r : Fin n → ℝ) (i : Fin n) (y : ℝ) :
    Opens hp r (r i) y := fun _ co s => unwind_short hp r i co s

theorem Opens.rev {hp : 0 < P} {r : Fin n → ℝ} (f : Opens hp r u v) :
    Opens hp r v u := by
  intro d co e
  have z := f (-d) (by simpa only [neg_sub] using co.neg) (by rw [abs_neg]; exact e)
  rw [← neg_sub,z,neg_neg]

namespace NearCost

theorem mono (f : NearCost n P a θ l u v h m) (t : 0 ≤ θ) (le : l ≤ b) :
    NearCost n P a θ b u v h m := by
  refine ⟨f.1.trans (Real.exp_le_exp.mpr (by linarith)),fun e => ?_⟩
  obtain ⟨d,c,s,r⟩ := f.2 e
  exact ⟨d,c,s,r.trans (Real.exp_le_exp.mpr (by nlinarith))⟩

theorem weight {hp : 0 < P} {r : Fin n → ℝ} (f : NearCost n P a θ l u v h m)
    (o : Opens hp r u v) (a₀ : 0 ≤ a) (t : 0 ≤ θ*l) :
    m ≤ Real.exp (h+θ*l-(unwind hp r v-unwind hp r u)) := by
  rcases le_or_gt m (Real.exp (h-a-P-1)) with e|e
  · exact e.trans (Real.exp_le_exp.mpr (by linarith [(abs_lt.mp (unwind_abs hp r u v)).2]))
  obtain ⟨d,c,s,x⟩ := f.2 e
  rw [o _ c s]
  exact x

theorem short {hp : 0 < P} {r : Fin n → ℝ} (f : NearCost n P a θ l u v h m)
    (o : Opens hp r u v) (e : Real.exp (h-a-1) < m) :
    |unwind hp r v-unwind hp r u| < P/4 := by
  obtain ⟨d,c,s,_⟩ := f.2 ((Real.exp_le_exp.mpr (by linarith)).trans_lt e)
  rw [o _ c s]
  exact s.trans_le (margin_le _ hp)

end NearCost

def Cost (P a θ l : ℝ) (p q u v : Fin n → ℝ) (M : Sq n K) : Prop :=
  ∀ j k, NearCost n P a θ l (u j) (v k) (q k-p j) ‖M j k‖

namespace Cost
variable {p q r s : Fin n → ℝ} {M : Sq n K}

theorem mono (f : Cost P a θ l p q r s M) (t : 0 ≤ θ) (le : l ≤ b) :
    Cost P a θ b p q r s M := fun j k => (f j k).mono t le

theorem both (f : Cost P a θ l p q r s M) (hp : 0 < P) (a₀ : 0 ≤ a)
    (t : 0 ≤ θ*l) (u : Fin n → ℝ) (o : ∀ j k, Opens hp u (r j) (s k)) :
    Both p q θ l (twist (unwind hp u ∘ r) (unwind hp u ∘ s) M) :=
  both_twist (fun j k => (f j k).1) (fun j k => (f j k).weight (o j k) a₀ t)

theorem window (f : Cost P a θ l p q r s M) (hp : 0 < P) (e : l ≤ 1) :
    Window P a p q r s (unwind hp r ∘ r) (unwind hp r ∘ s) M :=
  ⟨hp,fun _ => unwind_cong _ _ _,fun _ => unwind_cong _ _ _,
    fun j k => (f j k).1.trans (Real.exp_le_exp.mpr (by linarith)),
    fun j k => (f j k).short (Opens.first hp r j (s k))⟩

end Cost
end Tilt
end SphereIntegrality
end
