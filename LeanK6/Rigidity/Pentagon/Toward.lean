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

public import LeanK6.Rigidity.Pentagon.Charts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Inward

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open Moduli Moduli.RootCurve
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

open RootSpace Orbifold

variable [Fact (2 ≤ m)] {p q : Labelled m r} {C D : Tree m}
local notation "hm" => (Fact.out : 2 ≤ m)

theorem room_congr {a : p.proj ∈ C.vicinity} {b : q.proj ∈ C.vicinity} (e : p = q) :
    room p a = room q b := by subst q; rfl

def ray (δ : Path p q) (a : p.proj ∈ C.vicinity) (b : q.proj ∈ C.vicinity)
    (h : ∀ t, (δ t).proj ∈ C.vicinity) : Path (room p a) (room q b) :=
  ⟨⟨fun t => room (δ t) (h t),room_continuous δ.continuous h⟩,
    room_congr δ.source,room_congr δ.target⟩

omit [Fact (2 ≤ m)] in
theorem source_inside (δ : Path p q) (h : ∀ t, (δ t).proj ∈ C.vicinity) :
    p.proj ∈ C.vicinity := by simpa only [δ.source] using h 0

def approach (δ : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) : rootPoint p.proj ⟶ rootPoint q.proj :=
  transport (room p a) (room q b)
    (jump (comparison a (source_inside δ h) hp) ≫
      RootSpace.arc (ray δ (source_inside δ h) b h))

theorem approach_eq (δ : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) :
    approach δ hp a b h = rootSegment ((Path.Homotopic.Quotient.mk δ).map (rootForget m r)) :=
  specialization a (source_inside δ h) hp (ray δ (source_inside δ h) b h) δ

theorem approach_unique {C' D' : Tree m} (δ δ' : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (a' : p.proj ∈ C'.vicinity) (b' : q.proj ∈ D'.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) (h' : ∀ t, (δ' t).proj ∈ D'.vicinity) :
    approach δ hp a b h = approach δ' hp a' b' h' := by
  apply (root_paths hm p q).injective
  rw [approach_eq,approach_eq,root_segment_one,root_segment_one]

def endpoint (δ : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) : Labelled m r :=
  root_paths hm p q (approach δ hp a b h) • q

theorem endpoint_transport (δ : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) :
    endpoint δ hp a b h = rootEndpoint p ((Path.Homotopic.Quotient.mk δ).map (rootForget m r)) := by
  rw [endpoint,approach_eq]
  exact (root_segment hm p q _).2

theorem endpoint_label (δ : Path p q) (hp : p.proj ∈ chamber m r)
    (a : p.proj ∈ C.vicinity) (b : q.proj ∈ D.vicinity)
    (h : ∀ t, (δ t).proj ∈ D.vicinity) : endpoint δ hp a b h = q := by
  rw [endpoint,approach_eq,root_segment_one,one_smul]

omit [Fact (2 ≤ m)] in
def SmoothRay (δ : Path p q) : Prop :=
  ∀ t : I, 0 < t → ∃ u : Roots m r, (δ t).proj = u.toStable

omit [Fact (2 ≤ m)] in
theorem SmoothRay.through {δ : Path p q} (h : SmoothRay δ) (a : p.proj ∈ C.vicinity) (t : I) :
    (δ.symm t).proj ∈ C.vicinity := by
  change (δ (unitInterval.symm t)).proj ∈ C.vicinity
  rcases (show (0 : I) ≤ unitInterval.symm t from (unitInterval.symm t).property.1).eq_or_lt with e|e
  · rw [← e,δ.source]; exact a
  obtain ⟨u,hu⟩ := h _ e
  rw [hu]
  exact smooth_locus _ _

theorem SmoothRay.unique {δ δ' : Path p q} (h : SmoothRay δ) (h' : SmoothRay δ')
    (hq : q.proj ∈ chamber m r) (a : p.proj ∈ C.vicinity) (b : p.proj ∈ D.vicinity) :
    approach δ.symm hq (around _) a (h.through a) =
      approach δ'.symm hq (around _) b (h'.through b) :=
  approach_unique _ _ _ _ _ _ _ _ _

def SmoothRay.lift {δ : Path p q} (h : SmoothRay δ) (hq : q.proj ∈ chamber m r) :
    Labelled m r :=
  endpoint δ.symm hq (around _) (around _) (h.through (around _))

theorem SmoothRay.lift_eq {δ : Path p q} (h : SmoothRay δ) (hq : q.proj ∈ chamber m r) :
    h.lift hq = p :=
  endpoint_label _ _ _ _ _

end LeanK6.Divisibility.RootForms.Refinement.Inward
end
