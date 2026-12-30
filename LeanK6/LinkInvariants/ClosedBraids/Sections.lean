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
public import LeanK6.LinkInvariants.ClosedBraids.Closure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.LinkApprox Function Topology Set
open scoped unitInterval

variable {n : ℕ} {g h : Perm m} {S : Stereo} {Γ : Set S3}

def Sections (S : Stereo) (Γ : Set S3) {g : Perm m} (b : Travel g) : Prop :=
  ∀ (t : I) (z : ℂ), S.toSphere (tube ((t.val : Turn), z)) ∈ Γ ↔ z ∈ range (b t).val

theorem sections (S : Stereo) (b : Travel g) : Sections S (range (sphereClosed S b)) b :=
  sphere_section_iff S b

theorem Sections.ranges {g : Perm m} {h : Perm n} {b : Travel g} {d : Travel h}
    (hb : Sections S Γ b) (hd : Sections S Γ d) (t : I) : range (b t).val = range (d t).val :=
  Set.ext fun z => (hb t z).symm.trans (hd t z)

theorem Sections.size {g : Perm m} {h : Perm n} {b : Travel g} {d : Travel h}
    (hb : Sections S Γ b) (hd : Sections S Γ d) : m = n := by
  let e := (Equiv.ofInjective _ (b 0).property).trans ((Set.equivOfEq
    (hb.ranges hd 0)).trans (Equiv.ofInjective _ (d 0).property).symm)
  simpa using Fintype.card_congr e

theorem same_points (x y : Conf m) (e : range x.val = range y.val) : q x = q y := by
  have hf (i : Fin m) : ∃ j, x.val j = y.val i := by
    change y.val i ∈ range x.val
    rw [e]
    exact mem_range_self _
  choose f hf using hf
  have hi : Injective f := by
    intro i j hij
    apply y.property
    rw [← hf, hij, hf]
  let p : Perm m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have he : permute p x = y := Subtype.ext (funext hf)
  rw [← he, q_permute]

theorem Sections.determined {b : Travel g} {d : Travel h}
    (hb : Sections S Γ b) (hd : Sections S Γ d) : (⇑b : I → Conf m) = d := by
  refine (full m).covering.eq_of_comp_eq b.continuous d.continuous ?_ 0 ?_
  · exact funext fun t => same_points _ _ (hb.ranges hd t)
  · rw [b.source, d.source]

theorem Sections.ends {b : Travel g} {d : Travel h}
    (hb : Sections S Γ b) (hd : Sections S Γ d) : g = h := by
  have he := congrFun (hb.determined hd) 1
  rw [b.target, d.target] at he
  exact (full m).cancel (y := origin m) he

def Spells (S : Stereo) (Γ : Set S3) (w : List (Letter m)) : Prop :=
  ∃ (g : Perm m) (b : Travel g) (es : List (Event m)),
    Sections S Γ b ∧ Transcript b es ∧ es.map Event.letter = w

theorem Spells.size {v : List (Letter m)} {w : List (Letter n)}
    (hv : Spells S Γ v) (hw : Spells S Γ w) : m = n := by
  obtain ⟨_, _, _, h, _⟩ := hv
  obtain ⟨_, _, _, k, _⟩ := hw
  exact h.size k

theorem Spells.unique {v w : List (Letter m)} (hv : Spells S Γ v) (hw : Spells S Γ w) :
    v = w := by
  obtain ⟨g, b, es, hb, he, rfl⟩ := hv
  obtain ⟨h, d, fs, hd, hf, rfl⟩ := hw
  rw [hb.determined hd] at he
  rw [he.determined hf]

theorem spells (S : Stereo) (w : List (Letter m)) :
    Spells S (range (sphereClosed S (scan w))) w :=
  ⟨_, _, _, sections S (scan w), transcript w, events_letters w⟩

theorem sphere_reading (S : Stereo) (w : List (Letter m)) {b : Travel g} {es : List (Event m)}
    (hb : Sections S (range (sphereClosed S (scan w))) b) (he : Transcript b es) :
    g = endsAt w ∧ es = events w ∧ es.map Event.letter = w := by
  have hs := sections S (scan w)
  rw [hb.determined hs] at he
  exact ⟨hb.ends hs, he.determined (transcript w), he.recover w⟩

theorem sphere_word_injective (S : Stereo) :
    Injective (fun w : List (Letter m) => range (sphereClosed S (scan w))) := by
  intro v w h
  have hs := spells S v
  change range (sphereClosed S (scan v)) = range (sphereClosed S (scan w)) at h
  rw [h] at hs
  exact hs.unique (spells S w)

end LeanK6.Divisibility.SpatialBraid
end

