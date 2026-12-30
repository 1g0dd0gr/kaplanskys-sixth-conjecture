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

public import LeanK6.LinkInvariants.HeightIntervals.Local
public import LeanK6.LinkInvariants.HeightIntervals.Extend

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

open Braiding LeanK6.Statements.Links Layering CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 160000
variable {C : Type}
variable {color : V → C} {D R K L A : V → ℤ} {s s' r r' l l' : List V}
    {es fs : List (Event V)}

variable [Finite V] {X' Y' Z' : V → ℝ} {w : ℝ}

def Transfers (σ : Equiv.Perm V) (x y z X Y Z X' Y' Z' : V → ℝ) (color : V → C)
    (K L A : V → ℤ) (es fs : List (Event V)) (a b t u : ℝ) : Prop :=
  ∀ {s r s' r' : List V}, SectionAt σ x y z a X Y Z t s → SectionAt σ x y z b X Y Z u r →
    SectionAt σ x y z a X' Y' Z' t s' → SectionAt σ x y z b X' Y' Z' u r' →
    ∀ {p q f g}, Picture σ y color K (portion t u es) s r p →
      Picture σ y color L (portion t u fs) s' r' q →
      Swaps σ y color (elevation σ y z a) s s' f →
      Swaps σ y color (elevation σ y z b) r r' g → Square A f g p q

omit [Finite V] in
theorem split_picture (T : Trace σ X Y Z es)
    (g₁ : ¬ Critical σ X Y t) (g₂ : ¬ Critical σ X Y u)
    (ht : t < u) (hu : u < w) (s₀ : Slice σ X Y t s) (r₀ : Slice σ X Y u r)
    {p} (P : Picture σ y color K (portion t w es) s l p) :
    ∃ p₁ p₂, Picture σ y color K (portion t u es) s r p₁ ∧
      Picture σ y color K (portion u w es) r l p₂ ∧ Isotopic p (.stack p₁ p₂) := by
  have h (e : Event V) (he : e ∈ es) : e.height ≠ u :=
    fun eu => g₂ ((T.complete u).mpr ⟨e,he,eu⟩)
  rw [portion_split ht hu T.increasing h] at P
  exact P.split_at (runs_portion T g₁ g₂ ht s₀ r₀)

theorem Transfers.paste (sep : Separated σ x y z)
    (S : Trace σ X Y Z es) (T : Trace σ X' Y' Z' fs)
    (ab : Transfers σ x y z X Y Z X' Y' Z' color K L A es fs a b t u)
    (bc : Transfers σ x y z X Y Z X' Y' Z' color K L A es fs b c u w)
    (bt : SectionAt σ x y z b X Y Z u r) (bt' : SectionAt σ x y z b X' Y' Z' u r')
    (tu : t < u) (uw : u < w) :
    Transfers σ x y z X Y Z X' Y' Z' color K L A es fs a c t w := by
  intro s l s' l' sa lc sa' lc' p q f g P Q U W
  obtain ⟨p₁,p₂,P₁,P₂,ep⟩ := split_picture S sa.regular bt.regular tu uw sa.slice bt.slice P
  obtain ⟨q₁,q₂,Q₁,Q₂,eq⟩ := split_picture T sa'.regular bt'.regular tu uw sa'.slice bt'.slice Q
  obtain ⟨b',B⟩ := section_swaps bt bt' sep color
  rw [Square,translate_eq ep,translate_eq eq]
  exact paste_square (ab sa bt sa' bt' P₁ Q₁ U B) (bc bt lc bt' lc' P₂ Q₂ B W)

def Reach (σ : Equiv.Perm V) (x y z X Y Z X' Y' Z' : V → ℝ) (color : V → C)
    (K L A : V → ℤ) (es fs : List (Event V)) (a b : ℝ) : Prop :=
  ∃ U ∈ 𝓝 a, ∃ W ∈ 𝓝 b, ∀ t ∈ U, ∀ u ∈ W,
    Transfers σ x y z X Y Z X' Y' Z' color K L A es fs a b t u

theorem Reach.paste (ctr : Centered σ x y z)
    (r : Regular X Y) (r' : Regular X' Y') (S : Trace σ X Y Z es) (T : Trace σ X' Y' Z' fs)
    (ab : a < b) (bc : b < c) (fb : Free y b)
    (h : Reach σ x y z X Y Z X' Y' Z' color K L A es fs a b)
    (h' : Reach σ x y z X Y Z X' Y' Z' color K L A es fs b c)
    (cb : ∀ᶠ u in 𝓝 b, Controls σ x y z b X Y Z u)
    (cb' : ∀ᶠ u in 𝓝 b, Controls σ x y z b X' Y' Z' u) :
    Reach σ x y z X Y Z X' Y' Z' color K L A es fs a c := by
  obtain ⟨U,hU,W,hW,H⟩ := h
  obtain ⟨W',hW',G,hG,H'⟩ := h'
  have p := ((cb.and cb').and (eventually_mem_set.mpr (inter_mem hW hW'))).and
    (eventually_mem_set.mpr (Ioo_mem_nhds ab bc))
  obtain ⟨u,⟨⟨⟨cu,cu'⟩,⟨hu,hu'⟩⟩,⟨au,uc⟩⟩,reg⟩ :=
    avoid ((critical_finite r ctr.short).union (critical_finite r' ctr.short)) p
  obtain ⟨gu,gu'⟩ := not_or.mp reg
  obtain ⟨m,hm⟩ := slice_exists (σ:=σ) (x:=X) (y:=Y) (h:=u) gu
  obtain ⟨m',hm'⟩ := slice_exists (σ:=σ) (x:=X') (y:=Y') (h:=u) gu'
  refine ⟨_,inter_mem hU (Iio_mem_nhds au),_,inter_mem hG (Ioi_mem_nhds uc),?_⟩
  rintro t ⟨ht,tu⟩ w ⟨hw,uw⟩
  exact Transfers.paste ctr.space S T (H _ ht _ hu) (H' _ hu' _ hw)
    (r:=m) (r':=m') ⟨fb,gu,cu,hm⟩ ⟨fb,gu',cu',hm'⟩ tu uw

end LeanK6.Divisibility.Slabs
end

