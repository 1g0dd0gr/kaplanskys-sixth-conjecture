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
public import LeanK6.LinkInvariants.ClosedBraids.Decode

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.Divisibility.Braiding LeanK6.Statements.Links CategoryTheory
open LeanK6.Divisibility.LinkApprox Set Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5000
set_option maxRecDepth 5200

variable {C : Type} {p q : List C} {S : Stereo} {Γ : Set (S3 × C)}

def labeledImage {D : Type*} (f : Circles D → S3) (κ : D → C) : Set (S3 × C) :=
  range (fun x => (f x, κ x.1))

def shadow (Γ : Set (S3 × C)) : Set S3 := {x | ∃ a, (x, a) ∈ Γ}

theorem shadow_image {D : Type*} (f : Circles D → S3) (κ : D → C) :
    shadow (labeledImage f κ) = range f := by
  ext x
  exact ⟨fun ⟨_, y, hy⟩ => ⟨y, (Prod.mk.inj hy).1⟩,
    fun ⟨y, hy⟩ => ⟨κ y.1, y, Prod.ext hy rfl⟩⟩

def ColoredSections (S : Stereo) (Γ : Set (S3 × C)) (p : List C)
    {g : Perm p.length} (b : Travel g) : Prop :=
  ∀ (t : I) (z : ℂ) (a : C), (S.toSphere (tube ((t.val : Turn), z)), a) ∈ Γ ↔
    ∃ i, (b t).val i = z ∧ p.get i = a

theorem coloredSections (S : Stereo) (p : List C) {g : Perm p.length} (b : Travel g)
    (h : g ∈ young p.get) :
    ColoredSections S (labeledImage (sphereClosed S b) (color p.get h)) p b := by
  intro t z a
  constructor
  · rintro ⟨⟨c, s⟩, he⟩
    obtain ⟨hx, rfl⟩ := Prod.mk.inj he
    obtain ⟨i, hi, ei⟩ := (component_section b c t z).mp ⟨s, S.injective_toSphere hx⟩
    exact ⟨i, ei, congrArg (color p.get h) hi⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨s, hs⟩ := (component_section b (component g i) t z).mpr ⟨i, rfl, hi⟩
    exact ⟨⟨component g i, s⟩, Prod.ext (congrArg S.toSphere hs) rfl⟩

theorem ColoredSections.sections {g : Perm p.length} {b : Travel g}
    (h : ColoredSections S Γ p b) : Sections S (shadow Γ) b := by
  intro t z
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨i, hi, _⟩ := (h t z a).mp ha
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨p.get i, (h t z _).mpr ⟨i, hi, rfl⟩⟩

theorem ColoredSections.labels {g : Perm p.length} {h : Perm q.length}
    {b : Travel g} {d : Travel h} (hb : ColoredSections S Γ p b) (hd : ColoredSections S Γ q d) :
    p = q := by
  refine List.ext_get (hb.sections.size hd.sections) ?_
  intro i hi hj
  let k : Fin p.length := ⟨i, hi⟩
  obtain ⟨a, ha, he⟩ := (hd 0 _ _).mp ((hb 0 _ _).mpr ⟨k, rfl, rfl⟩)
  rw [d.source, b.source] at ha
  have e : a.val = i := Nat.cast_injective (R := ℝ) (congrArg Complex.re ha)
  rw [show a = ⟨i, hj⟩ from Fin.ext e] at he
  exact he.symm

def ReadsTangle (S : Stereo) (Γ : Set (S3 × C)) (t : Tangle C .empty .empty) : Prop :=
  ∃ (p : List C) (g : Perm p.length) (b : Travel g) (es : List (Event p.length))
    (f : row p ⟶ row p), ColoredSections S Γ p b ∧ Transcript b es ∧
      Decodes ((es.map Event.letter).map step) p p f ∧
      translate t = traceEnds (a := 1) (b := 1) (Closure.ends p) f

def ReadsLink (S : Stereo) (Γ : Set (S3 × C)) (L : FramedLink C) : Prop :=
  ∃ t, ReadsTangle S Γ t ∧ Quot.mk Isotopic t = L

theorem ReadsTangle.unique {t u : Tangle C .empty .empty}
    (ht : ReadsTangle S Γ t) (hu : ReadsTangle S Γ u) : Isotopic t u := by
  obtain ⟨p, g, b, es, f, hb, he, hf, et⟩ := ht
  obtain ⟨q, h, d, fs, k, hd, hk, hfk, eu⟩ := hu
  obtain rfl := hb.labels hd
  rw [hb.sections.determined hd.sections] at he
  rw [he.determined hk] at hf
  have ef : f = k := eq_of_heq (hf.determined hfk).2
  apply (depicted _ _).mp
  rw [← translate_closed, ← translate_closed, et, eu, ef]

theorem ReadsLink.unique {L K : FramedLink C}
    (hL : ReadsLink S Γ L) (hK : ReadsLink S Γ K) : L = K := by
  obtain ⟨t, ht, rfl⟩ := hL
  obtain ⟨u, hu, rfl⟩ := hK
  exact Quot.sound (ht.unique hu)

def imageOf (S : Stereo) (u : Script p p) : Set (S3 × C) :=
  labeledImage (sphereClosed S (scan (code u))) (paint u)

theorem reads_closed (S : Stereo) (u : Script p p) :
    ReadsTangle S (imageOf S u) (Braiding.closed u.draw) := by
  refine ⟨p, _, _, _, u.read, coloredSections S p (scan (code u)) (code_colored u),
    transcript _, ?_, translated_closure _⟩
  rw [events_letters]
  exact decodes_letters u _ rfl

theorem reads_link (S : Stereo) (u : Script p p) :
    ReadsLink S (imageOf S u) (Closure.close u.draw) :=
  ⟨_, reads_closed S u, rfl⟩

theorem reads_closed_iff (S : Stereo) (u : Script p p) (t : Tangle C .empty .empty) :
    ReadsTangle S (imageOf S u) t ↔ Isotopic t (Braiding.closed u.draw) := by
  refine ⟨fun h => h.unique (reads_closed S u), fun h => ?_⟩
  obtain ⟨p, g, b, es, f, hb, he, hf, e⟩ := reads_closed S u
  exact ⟨_, _, _, _, _, hb, he, hf, (translate_eq h).trans e⟩

theorem reads_link_iff (S : Stereo) (u : Script p p) (L : FramedLink C) :
    ReadsLink S (imageOf S u) L ↔ L = Closure.close u.draw :=
  ⟨fun h => h.unique (reads_link S u), fun e => e.symm ▸ reads_link S u⟩

end LeanK6.Divisibility.SpatialBraid
end

