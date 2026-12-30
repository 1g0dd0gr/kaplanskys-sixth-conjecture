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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Residue

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module Finset
open scoped Classical ContDiff
namespace ComplexAnalysis
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x y : E} {c z w : ℂ} {R : ℝ} {f b : E × ℂ → ℂ}

def fiber (f : E × ℂ → ℂ) (x : E) (z : ℂ) := f (x,z)

def nr (f : ℂ → ℂ) (c : ℂ) (R : ℝ) := ∑ w ∈ zeros f c R, analyticOrderNatAt f w

structure Tube (f : E × ℂ → ℂ) (x : E) (c : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  inside : ∀ z ∈ closedBall c R, Hol f (x,z)
  boundary : ∀ z ∈ sphere c R, f (x,z) ≠ 0

theorem fiber_hol (h : Hol f (x,z)) : Hol (fiber f x) z :=
  h.comp_of_eq ((Hol.const x).prod (Hol.id z)) rfl

theorem fiber_deriv (h : Hol f (x,z)) : deriv (fiber f x) z = fderiv ℂ f (x,z) (0,1) :=
  (partial_right h.diff).hasDerivAt.deriv

theorem uniform_hol {K : Set ℂ} (k : IsCompact K) (h : ∀ z ∈ K, Hol f (x,z)) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, Hol f (y,z) :=
  k.eventually_forall_of_forall_eventually (P := fun y z => Hol f (y,z))
    (fun _ a => (h _ a).near)

theorem uniform_ne {K : Set ℂ} (k : IsCompact K) (h : ∀ z ∈ K, Hol f (x,z)) (a : ∀ z ∈ K, f (x,z) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ K, f (y,z) ≠ 0 :=
  k.eventually_forall_of_forall_eventually (P := fun y z => f (y,z) ≠ 0)
    (fun _ m => (h _ m).cont.eventually_ne (a _ m))

theorem nat_separate {a b : ℕ} (k : dist (a:ℂ) (b:ℂ) < 1) : a = b := by
  rw [dist_eq_norm,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k
  rcases lt_trichotomy a b with h|h|h
  · have t : (a:ℝ)+1 ≤ b := by exact_mod_cast h
    linarith [abs_lt.mp k]
  · exact h
  have t : (b:ℝ)+1 ≤ a := by exact_mod_cast h
  linarith [abs_lt.mp k]

namespace Tube
variable (h : Tube f x c R)
include h

theorem disc : Disc (fiber f x) c R :=
  ⟨h.pos,fun _ a => fiber_hol (h.inside _ a),h.boundary⟩

theorem near : ∀ᶠ y in 𝓝 x, Tube f y c R :=
  ((uniform_hol (isCompact_closedBall c R) h.inside).and (uniform_ne (isCompact_sphere c R)
    (fun w m => h.inside w (sphere_subset_closedBall m)) h.boundary)).mono
      fun _ e => ⟨h.pos,e.1,e.2⟩

theorem formula (k : ∀ z ∈ closedBall c R, Hol b (x,z)) :
    CInt c R (fun z => fderiv ℂ f (x,z) (0,1) / f (x,z) * b (x,z)) =
      sumZeros (fiber f x) c R (fiber b x) := by
  rw [← h.disc.formula (fun z m => fiber_hol (k z m))]
  apply CInt_congr h.pos.le
  intro z e
  dsimp only
  rw [fiber_deriv (h.inside z (sphere_subset_closedBall e))]
  rfl

variable [FiniteDimensional ℂ E]

theorem hol_sum (k : ∀ z ∈ closedBall c R, Hol b (x,z)) :
    Hol (fun y => sumZeros (fiber f y) c R (fiber b y)) x := by
  let L := fun p => fderiv ℂ f p (0,1) / f p * b p
  have t (w) (e : w ∈ sphere c R) : Hol L (x,w) := by
    have d := h.inside w (sphere_subset_closedBall e)
    exact ((d.dir _).div d (h.boundary _ e)).mul (k _ (sphere_subset_closedBall e))
  apply (CInt_hol h.pos.le t).congr
  filter_upwards [h.near,uniform_hol (isCompact_closedBall c R) k] with y a l using a.formula l

theorem nr_constant : ∀ᶠ y in 𝓝 x, nr (fiber f y) c R = nr (fiber f x) c R := by
  have l := (h.hol_sum (b := fun _ => 1) fun _ _ => Hol.const _).cont
  have k (y : E) : sumZeros (fiber f y) c R (fiber (fun _ => 1) y) =
      (nr (fiber f y) c R:ℂ) := by simp only [sumZeros,fiber,nr,mul_one,Nat.cast_sum]
  filter_upwards [l.eventually (ball_mem_nhds _ one_pos)] with y v
  rw [k,k] at v
  exact nat_separate v

end Tube

theorem Disc.card_le {g : ℂ → ℂ} (k : Disc g c R) :
    (zeros g c R).card ≤ nr g c R := by
  simpa [nr] using sum_le_sum (s := zeros g c R) fun _ e => (show 1 ≤ _ from k.mult_pos e)

end ComplexAnalysis

end Tilt
end SphereIntegrality
end
