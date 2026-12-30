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
public import LeanK6.TensorNorms.SimpleObjects.MarkedTwist

@[expose] public section
noncomputable section

namespace LeanK6.Structure.Shape.WordCategory
open CategoryTheory MonoidalCategory

section Nonzero

variable {𝒞 : Type} [Category 𝒞] [Preadditive 𝒞] {X Y : 𝒞}

theorem unitor_ne (e : X ≅ Y) (hn : 𝟙 Y ≠ 0) : e.inv ≠ 0 := by
  intro he
  apply hn
  rw [← e.inv_hom_id,he,Limits.zero_comp]

variable [MonoidalCategory 𝒞] [MonoidalPreadditive 𝒞]

theorem coevaluation_ne (E : ExactPairing X Y) (hn : 𝟙 X ≠ 0) : E.coevaluation' ≠ 0 := by
  intro he
  have eq := E.evaluation_coevaluation'
  rw [he,MonoidalPreadditive.zero_whiskerRight,Limits.zero_comp] at eq
  apply hn
  simpa using congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) eq.symm

theorem reverse_coevaluation_ne [BraidedCategory 𝒞] {K : Type} [Field K] [Linear K 𝒞]
    (P : ExactPairing X Y) (Q : ExactPairing Y X) {z : Kˣ}
    (hz : (twistIso P Q).hom = (z : K) • 𝟙 X) (hn : 𝟙 X ≠ 0) :
    Q.coevaluation' ≠ 0 := by
  intro he
  apply smul_ne_zero z.ne_zero hn
  rw [← hz,twistIso_hom,he,MonoidalPreadditive.whiskerLeft_zero,Limits.comp_zero]
  simp

end Nonzero
end LeanK6.Structure.Shape.WordCategory

namespace LeanK6.Structure.Shape.Coherent
open LeanK6.Rigidity LeanK6.Tree LeanK6.Tree.WordRoute LeanK6.Exhaust
open LeanK6.Structure.Shape.WordCategory CategoryTheory MonoidalCategory

attribute [local implicit_reducible] copies Copies.singleton Copies.product Copies.flip
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

variable {S K : Type} [Field K] [Fintype S] [DecidableEq S] {D : Shape S} {F : Rules S}
  {y : D.Entry F → K} (h : D.Coherent F y)
  (ht : ∀ a, ∃ z : Kˣ, (atom h a).twist.hom = (z : K) • 𝟙 _)
include ht

theorem marks (m : Mark S) : ∃ i, D.inclusion F y m i ≠ 0 := by
  by_contra! hz
  cases m with
  | left a =>
    apply unitor_ne (λ_ (atom h a)) ((simples h).nonzero a)
    change (leftIn D F (.atom a)).coeff y = 0
    funext e
    ext i ⟨ha⟩
    subst e
    simp [leftIn,emit,hz]
  | right a =>
    apply unitor_ne (ρ_ (atom h a)) ((simples h).nonzero a)
    change (rightIn D F (.atom a)).coeff y = 0
    funext e
    ext i ⟨ha⟩
    subst e
    simp [rightIn,emit,hz]
  | cup a =>
    let X := atom h (D.dual a)
    obtain ⟨z,hturn⟩ := ht (D.dual a)
    apply reverse_coevaluation_ne (HasRightDual.exact (X := X)) (HasLeftDual.exact (Y := X))
      (z := z) hturn ((simples h).nonzero (D.dual a))
    change (cup D F (.atom (D.dual a))).coeff y = 0
    funext e
    ext ⟨b,c,⟨hb⟩,j,r⟩ ⟨rfl⟩
    have hba := h.involution.injective hb
    subst b
    obtain ⟨rfl⟩ := j
    simp [cup,directPair,hz]
  | opposite a =>
    let X := atom h (D.dual a)
    apply coevaluation_ne (HasRightDual.exact (X := X)) ((simples h).nonzero (D.dual a))
    change (cupLeft D F (.atom (D.dual a))).coeff y = 0
    funext e
    ext ⟨c,b,j,⟨hb⟩,r⟩ ⟨rfl⟩
    have hba := h.involution.injective hb
    subst b
    obtain ⟨rfl⟩ := j
    simp [cupLeft,reversePair,hz]

theorem marks_after_field_map {L : Type} [Field L] (κ : K →+* L) (m : Mark S) :
    D.up F (κ ∘ y) m ≠ 0 := by
  obtain ⟨i,hi⟩ := h.marks ht m
  intro hz
  apply (map_ne_zero κ).mpr hi
  change D.up F (κ ∘ y) m (single F.n (D.label m) i) (emptyIndex F) = 0
  rw [hz,Matrix.zero_apply]

end LeanK6.Structure.Shape.Coherent
end
