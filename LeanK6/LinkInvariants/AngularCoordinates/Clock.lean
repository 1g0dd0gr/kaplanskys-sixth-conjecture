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

public import LeanK6.LinkInvariants.CrossingSequence.Reading

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Angular
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg Radial SweepRead Spatial
open scoped Classical ContDiff
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {A B : Leg m}
    {f h : Component g → ℝ → E3} {c : Component g}

theorem slot_exists (g : Equiv.Perm (Fin m)) (i : Fin m) :
    ∃ k : ℤ, (g ^ k) (component g i).out = i :=
  (component_eq_iff g _ _).mp (component_out _)

def slot (g : Equiv.Perm (Fin m)) (i : Fin m) := (slot_exists g i).choose

theorem slot_spec (g : Equiv.Perm (Fin m)) (i : Fin m) :
    (g ^ slot g i) (component g i).out = i := (slot_exists g i).choose_spec

def entry (g : Equiv.Perm (Fin m)) : Leg m → Fin m
  | rise i => i
  | fall j => g.symm j

def angle : Leg m → ℝ → ℝ
  | rise _, s => s
  | fall _, s => 1/2-s

def part (g : Equiv.Perm (Fin m)) (A : Leg m) := component g (entry g A)

def clock (g : Equiv.Perm (Fin m)) (A : Leg m) (s : ℝ) :=
  (angle A s + slot g (entry g A)) / turns (part g A)

def paths (f : Component g → ℝ → E3) (A : Leg m) (s : ℝ) :=
  f (part g A) (clock g A s)

theorem paths_orbit (b : Travel g) (ε : ℝ) (A : Leg m) (s : ℝ) :
    paths (orbit b ε) A s = wave b ε (entry g A) (angle A s) := by
  have ht := turns_pos (part g A)
  rw [paths,orbit,clock,mul_div_cancel₀ _ (by positivity),wave_add,part,slot_spec]

theorem paths_quick (b : Travel g) (ε : ℝ) :
    paths (orbit (quick b) ε) = arc b ε := by
  funext A s
  rw [paths_orbit]
  cases A <;> rfl

theorem periodic_substitute (e : Embedded f) (p : ∀ c, Periodic (h c) 1)
    {c d : Component g} (t : f c s = f d u) : h c s = h d u := by
  obtain ⟨rfl,k,rfl⟩ := e _ _ _ _ t
  exact periodic_add_int (p _) _ _

theorem paths_substitute (e : Embedded f) (p : ∀ c, Periodic (h c) 1)
    (t : paths f A s = paths f B u) : paths h A s = paths h B u :=
  periodic_substitute e p t

theorem full_wave (b : Travel g) (ε : ℝ) (c : Component g) (t : ℝ) :
    ∃ A, ∃ s ∈ band, paths (orbit b ε) A s = orbit b ε c t := by
  let z := (turns c : ℝ) * t
  let k := ⌊z+1/4⌋
  let s : ℝ := z - k
  let i := (g^k) c.out
  have e : orbit b ε c t = wave b ε i s := by
    change wave b ε c.out z = _
    rw [show z = s + k by dsimp [s]; ring, wave_add]
  have hl : -(1/4) ≤ s := by dsimp [s,k]; linarith [Int.floor_le (z+1/4)]
  have hu : s < 3/4 := by dsimp [s,k]; linarith [Int.lt_floor_add_one (z+1/4)]
  rcases le_or_gt s (1/4) with r|r
  · exact ⟨rise i,s,⟨hl,r⟩,(paths_orbit ..).trans e.symm⟩
  refine ⟨fall (g i),1/2-s,⟨by linarith,by linarith⟩,?_⟩
  rw [paths_orbit,e,entry,angle,Equiv.symm_apply_apply,sub_sub_cancel]

theorem full_paths (b : Travel g) (p : ∀ c, Periodic (f c) 1) (c : Component g) (t : ℝ) :
    ∃ A, ∃ s ∈ band, paths f A s = f c t := by
  obtain ⟨A,s,u,e⟩ := full_wave b 1 c t
  exact ⟨A,s,u,periodic_substitute (embedded_orbit b one_pos) p e⟩

theorem paths_joined (b : Travel g) (p : ∀ c, Periodic (f c) 1) : Joined g (paths f) := by
  constructor
  · intro i
    apply paths_substitute (embedded_orbit b one_pos) p
    rw [paths_orbit,paths_orbit,entry,entry,angle,angle,
      show (1/2 - -(1/4) : ℝ) = -(1/4)+(↑(1 : ℤ) : ℝ) by norm_num, wave_add,zpow_one,
      Equiv.apply_symm_apply]
  · intro i
    apply paths_substitute (embedded_orbit b one_pos) p
    rw [paths_orbit,paths_orbit,entry,entry,angle,angle,
      show (1/2 - 1/4 : ℝ) = 1/4 by norm_num,Equiv.symm_apply_apply]

end LeanK6.Divisibility.Angular
end

