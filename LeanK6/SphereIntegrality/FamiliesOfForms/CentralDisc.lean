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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Radial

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Data A} {q : F → E} {s t u : F} {V : Set F}

namespace Data
variable {H J : FieldValues F E} {B : D.Frame q}

theorem direction (m : p ∈ D.U) :
    ∃ v : E, ∀ᶠ t in 𝓝[≠] (0:ℂ), p + t • v ∈ D.good := by
  by_cases e : D.det p = 0
  · have b : ∃ᶠ y in 𝓝[≠] p, D.det y ≠ 0 := freq_ne.mpr ((D.freq m).mono
      fun y a => ⟨by rintro rfl; exact a.2 e,a.2⟩)
    obtain ⟨v,_,d⟩ := ComplexAnalysis.direction (D.hol_det m) b
    refine ⟨v,?_⟩
    filter_upwards [d,(ray_tendsto p v).eventually (D.op.eventually_mem m) |>.filter_mono
      nhdsWithin_le_nhds] with y r u using ⟨u,r⟩
  exact ⟨0,.of_forall fun _ => by simpa using (show p ∈ D.good from ⟨m,e⟩)⟩

theorem tight_near [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (c : Hol q s) (m : q s ∈ A.U) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ y in 𝓝 s, Tight A q M y := by
  obtain ⟨K,b,l⟩ := bounded m
  refine ⟨K*(‖fderiv ℂ q s‖+1),by positivity,?_⟩
  filter_upwards [c.cont.eventually l,c.deriv.cont.norm.eventually (gt_mem_nhds (lt_add_one _))]
    with y a d w u
  obtain ⟨i,rfl⟩ := support_mem.mp u
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (a i) (le_of_lt d) (norm_nonneg _) b.le)

def shift (v : E) (x : E × ℂ) := x.1 + x.2 • v

theorem shift_hol (v : E) (x : E × ℂ) : Hol (shift v) x :=
  Hol.fst.add (Hol.snd.smul (Hol.const _))

theorem shift_zero (v x : E) : shift v (x,0) = x := by simp [shift]

def central (p : E) (t : ℂ) : E × ℂ := (p,t)

theorem central_hol (p : E) (t : ℂ) : Hol (central p) t := (Hol.const p).prod (Hol.id _)

def seed (D : Data A) (p v : E) : FieldValues (E × ℂ) E :=
  D.restart (shift v) (central p) Prod.snd (D.radial (shift v ∘ central p))

variable {v : E} {t : ℂ}

theorem seed_near [FiniteDimensional ℂ E] (m : p ∈ D.U) (a : ∀ᶠ t in 𝓝[≠] (0:ℂ), p+t • v ∈ D.good) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ᶠ y in 𝓝 (p,t), y ∈ D.locus (shift v) ∧ PotentialAt A (shift v) (D.seed p v) y) ∧
      ∀ w ∈ A.support (shift v (p,t)), ‖D.seed p v (p,t) w‖ ≤ M*‖t‖ := by
  let q := shift v ∘ central p
  have l (t) : Hol q t := (shift_hol v _).comp (central_hol _ _)
  obtain ⟨M,e,k⟩ := tight_near (l 0) (by simpa [q,central,shift] using D.sub m)
  have b := radial_near (D := D) e (q := q) (a.and
    (k.filter_mono nhdsWithin_le_nhds) |>.mono fun z s => ⟨⟨s.1,l z⟩,s.2⟩)
  refine ⟨M,e,?_⟩
  filter_upwards [a,b,mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp b).eventually_nhds,eventually_mem_nhdsWithin] with t d u r n
  have c : (p,t) ∈ D.locus (shift v) := ⟨d,shift_hol _ _⟩
  constructor
  · have f : ∀ᶠ z in 𝓝 t, PotentialAt A q (D.radial q) z :=
      (r.and (eventually_ne_nhds n)).mono fun _ j => (j.1 j.2).1
    obtain ⟨B,g⟩ := frame_at c
    have h : Continuous (central p ∘ (Prod.snd : E × ℂ → ℂ)) :=
      continuous_const.prodMk continuous_snd
    filter_upwards [B.op.eventually_mem g,h.continuousAt.eventually (B.op.eventually_mem g),
      continuous_snd.continuousAt.eventually f.eventually_nhds] with y z i j
    exact ⟨B.sub z,restart_at ((B.cv.segment_subset i z).trans B.sub) (central_hol _ _)
      continuous_snd.continuousAt j⟩
  intro w j
  rw [seed,restart,show central p (p,t).2 = (p,t) from rfl,carry_origin c _ j]
  exact u.2 w j

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
