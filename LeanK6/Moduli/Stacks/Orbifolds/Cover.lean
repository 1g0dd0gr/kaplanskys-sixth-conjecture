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

public import LeanK6.Moduli.Stacks.Orbifolds.Canonical
public import LeanK6.Moduli.MapsOfSlices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Cochain
open LeanK6.Statements.Slices (slice along transport transport_flat slice_algebraic)

variable {A D N : Cover} {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

namespace Point

variable (ρ : N.group →* Module.End ℂ E)

def frame (N : Cover) (ρ : N.group →* Module.End ℂ E) : LocalSystem (Point N) where
  fiber _ := E
  T p := ρ (label p)
  id _ x := by change ρ 1 x = x; rw [map_one]; rfl
  comp p q x := by
    change ρ (label p * label q) x = ρ (label p) (ρ (label q) x)
    rw [map_mul]; rfl

theorem frame_semisimple (hρ : Semisimple ρ) : (frame N ρ).Semisimple :=
  fun x => hρ.onto (f := (atVertex x).symm.toMonoidHom) (atVertex x).symm.surjective

def frameZ : Z ρ →ₗ[ℂ] (frame N ρ).Z where
  toFun z := ⟨fun _ _ p => z.val (label p),fun _ _ _ p q => z.property (label p) (label q)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frameH : H1 ρ →ₗ[ℂ] (frame N ρ).H :=
  Submodule.mapQ _ _ (frameZ ρ) (by
    rintro _ ⟨w,rfl⟩
    exact ⟨fun _ => w,rfl⟩)

theorem frame_restrict (c : H1 ρ) (x : Point N) :
    restrict (frame N ρ) x (frameH ρ c) = c := by
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

theorem frame_integral (h : Theory) (s : h.Str N) (hρ : Semisimple ρ) (c : H1 ρ)
    (r : Cover.Map A N) (x y : A.space) :
    ((canonical h s).lift (frame N ρ) (frame_semisimple ρ hρ) (frameH ρ c)).val _ _
      ((map r).map (edge (⟨y⟩ : Point A) ⟨x⟩ 1)) = h.form s ρ c (r.map x) (r.map y) := by
  change integral h s (frame N ρ) (frameH ρ c) ((map r).map (edge (⟨y⟩ : Point A) ⟨x⟩ 1)) = _
  unfold integral
  rw [frame_restrict,finish_map]
  change h.form s ρ c (r.map ((1 : A.group) • x)) (r.map y) = _
  rw [one_smul]

end Point

open Point

variable (f : Cover.Map (A.prod D) N) (ρ : N.group →* Module.End ℂ E)
  (h : Theory) {sA : h.Str A} {sD : h.Str D} {sN : h.Str N}

theorem lemma_4_1_on_slices
    (hf : ∀ d, h.Alg sA sN (slice f d)) (hρ : Semisimple ρ) (c : H1 ρ)
    (d d' : D.space) (γ : D.group) (x y : A.space) :
    h.form sN ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (h.form sN ρ c ((slice f d).map x) ((slice f d).map y)) := by
  rw [← frame_integral ρ h sN hρ c (slice f d') x y,← frame_integral ρ h sN hρ c (slice f d) x y]
  exact path_lemma_4_1 (family f) (frame N ρ) (frame_semisimple ρ hρ) (frameH ρ c)
    (edge (⟨d⟩ : Point D) ⟨d'⟩ γ) (admissible h sA (hf d)) (admissible h sA (hf d'))
    (edge (⟨y⟩ : Point A) ⟨x⟩ 1)

theorem lemma_4_1 (hf : h.Alg (h.prod sA sD) sN f) (hρ : Semisimple ρ) (c : H1 ρ)
    (d d' : D.space) (γ : D.group) (x y : A.space) :
    h.form sN ρ c ((slice f d').map x) ((slice f d').map y) =
      transport f ρ γ (h.form sN ρ c ((slice f d).map x) ((slice f d).map y)) :=
  lemma_4_1_on_slices f ρ h (slice_algebraic f h hf) hρ c d d' γ x y

end LeanK6.Divisibility.Orbifold
end
