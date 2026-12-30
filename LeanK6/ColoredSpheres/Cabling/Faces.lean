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

public import LeanK6.ColoredSpheres.Cabling.Moduli
public import LeanK6.ColoredSpheres.Cabling.Marking

@[expose] public section

set_option autoImplicit false

/-! §§4.1–4.2. The pullback of a semisimple local system along the
clutching maps remains semisimple. Every increasing list of cuts is
reached by clutching with three-pointed spheres. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {r : ℕ}

theorem skip_cuts (m s : ℕ) : Cuts (skip s) m (m+1) := by
  constructor
  · intro a b hab _
    unfold skip
    split_ifs <;> omega
  · unfold skip
    split_ifs <;> omega

theorem band_unique {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) (f : Twisted t r →* Twisted n r)
    (hf : ∀ a b, a < b → b ≤ t → f (geo r t a b) = geo r n (β a) (β b)) : f = band r h := by
  apply hom_ext
  intro a b hab hb
  rw [hf a b hab hb,band_geo h hab hb]

theorem band_fixed {β : ℕ → ℕ} {t : ℕ} (h : Cuts β t t) : band r h = MonoidHom.id _ := by
  symm
  apply band_unique
  intro a b hab hb
  rw [h.fixed a (by omega),h.fixed b hb]
  rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

namespace LeanK6.PeriodMaps.Harmonic.TwistedSpheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {h : Theory} {r : ℕ} (M : TwistedSpheres h r)
  {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

include M in
theorem semisimple_outer {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s)
    (ρ : Twisted n r →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Semisimple (ρ.comp (outerHom r e ha (by omega))) := by
  have h₁ := h.semisimple (M.glue_alg e ha ht hs (by omega)) ρ hρ
  obtain ⟨y⟩ := M.exists_point s hs
  have h₂ := h.semisimple (h.alg_left (M.str t ht) (M.str s hs) y) _ h₁
  have q : (ρ.comp (clutchHom r e ha (by omega))).comp (MonoidHom.inl (Twisted t r) (Twisted s r)) =
      ρ.comp (outerHom r e ha (by omega)) := by rw [MonoidHom.comp_assoc,clutch_inl]
  rw [← q]
  exact h₂

include M in
theorem semisimple_inner {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s)
    (ρ : Twisted n r →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Semisimple (ρ.comp (innerHom r e ha)) := by
  have h₁ := h.semisimple (M.glue_alg e ha ht hs (by omega)) ρ hρ
  obtain ⟨x⟩ := M.exists_point t ht
  have h₂ := h.semisimple (h.alg_right (M.str t ht) (M.str s hs) x) _ h₁
  have q : (ρ.comp (clutchHom r e ha (by omega))).comp (MonoidHom.inr (Twisted t r) (Twisted s r)) =
      ρ.comp (innerHom r e ha) := by rw [MonoidHom.comp_assoc,clutch_inr]
  rw [← q]
  exact h₂

include M in
theorem semisimple_move {m : ℕ} (hm : 2 ≤ m) (c : Disk m)
    (ρ : Twisted m r →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Semisimple (ρ.comp (conjDisk r c)) :=
  h.semisimple (M.move_alg c hm) ρ hρ

include M in
/-- Clutching with one three-pointed sphere. -/
theorem semisimple_face {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m+1)
    (ρ : Twisted (m+1) r →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Semisimple (ρ.comp (band r (skip_cuts _ s))) := by
  rcases Nat.eq_zero_or_pos s with rfl|pos
  · have q : innerHom r (t := 2) (s := m) (n := m+1) (a := 1) (by omega) (by omega) =
        band r (skip_cuts m 0) := band_unique _ _ fun a b hab hb => by
      rw [inner_geo _ _ hab hb,skip,skip,ite_eq_right (by omega),ite_eq_right (by omega),
        Nat.add_comm 1 a,Nat.add_comm 1 b]
    rw [← q]
    exact M.semisimple_inner _ _ le_rfl hm ρ hρ
  by_cases hs' : s = m+1
  · have q : innerHom r (t := 2) (s := m) (n := m+1) (a := 0) (by omega) (by omega) =
        band r (skip_cuts _ s) := band_unique _ _ fun a b hab hb => by
      rw [inner_geo _ _ hab hb,skip,skip,ite_eq_left (by omega),ite_eq_left (by omega),
        Nat.zero_add,Nat.zero_add]
    rw [← q]
    exact M.semisimple_inner _ _ le_rfl hm ρ hρ
  · have q : outerHom r (t := m) (s := 2) (n := m+1) (a := s-1) (by omega) (by omega) (by omega) =
        band r (skip_cuts _ s) := band_unique _ _ fun a b hab hb => by
      have k (x : ℕ) : outerCut (s-1) 2 x = skip s x := by
        unfold outerCut skip
        split_ifs <;> omega
      rw [outer_geo _ _ _ hab hb,k,k]
    rw [← q]
    exact M.semisimple_outer _ _ hm le_rfl ρ hρ

include M in
/-- §4.1. The local system on every sphere obtained by clutching. -/
theorem semisimple_band {β : ℕ → ℕ} {m n : ℕ} (hm : 2 ≤ m) (hβ : Cuts β m n)
    (ρ : Twisted n r →* Module.End ℂ E) (hρ : Semisimple ρ) :
    Semisimple (ρ.comp (band r hβ)) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = m+d := ⟨n-m,by have := hβ.size; omega⟩
  induction d generalizing β with
  | zero => rw [band_fixed]; exact hρ
  | succ d ih =>
    obtain ⟨s,hs,β',h',back⟩ := hβ.exists_skip
    have q : band r hβ = (band r (skip_cuts _ s)).comp (band r h') := by
      symm
      apply band_unique
      intro a b hab hb
      rw [MonoidHom.comp_apply,band_geo h' hab hb,
        band_geo _ (h'.mono a b hab hb) ((h'.le hb le_rfl).trans h'.last),back a (by omega),back b hb]
    rw [q,← MonoidHom.comp_assoc]
    exact ih h' _ (M.semisimple_face (by omega) hs ρ hρ)

end LeanK6.PeriodMaps.Harmonic.TwistedSpheres
end
