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
public import LeanK6.LinkInvariants.GeneralPosition.Neighborhood
public import LeanK6.LinkInvariants.GeneralPosition.Stability

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.LinkPosition

variable {V : Type*}

open Filter Topology

variable {C : Type} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
  {color : V → C} {es : List (Event V)}

theorem signs_preserve_diagram (S : Signs σ x y z X Y Z)
    (D : InteriorsDisjoint σ x y z) (hc : ∀ i, color (σ i) = color i) [Finite V] :
    InteriorsDisjoint σ X Y Z ∧
      diagram S.target S.noShort Z hc = diagram S.source S.noShort z hc ∧
      ∀ k : V → ℤ,
        correctedDiagram S.target S.noShort Z hc k = correctedDiagram S.source S.noShort z hc k ∧
        correctionRecord S.target S.noShort Z hc k = correctionRecord S.source S.noShort z hc k :=
  ⟨S.spatial D,(S.diagram_eq D hc).symm,fun k =>
    ⟨(S.corrected_eq D hc k).symm,(S.record_eq D hc k).symm⟩⟩

theorem trace_locally_constant [Finite V] (r : Regular x y) (s : NoShort σ)
    (D : InteriorsDisjoint σ x y z) (T : Trace σ x y z es) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X Y Z : V → ℝ,
      (∀ i, |X i - x i| < ε) → (∀ i, |Y i - y i| < ε) → (∀ i, |Z i - z i| < ε) →
      Regular X Y ∧ InteriorsDisjoint σ X Y Z ∧ Trace σ X Y Z (es.map (reheight σ X Y)) := by
  obtain ⟨ε,hε,hs⟩ := signs_radius r s z
  refine ⟨ε,hε,fun X Y Z a b c => ?_⟩
  have S := hs X Y Z a b c
  exact ⟨S.target,S.spatial D,S.trace D.depth T⟩

theorem diagram_locally_constant [Finite V] (r : Regular x y) (s : NoShort σ)
    (D : InteriorsDisjoint σ x y z) (hc : ∀ i, color (σ i) = color i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X Y Z : V → ℝ,
      (∀ i, |X i - x i| < ε) → (∀ i, |Y i - y i| < ε) → (∀ i, |Z i - z i| < ε) →
      ∃ R : Regular X Y, InteriorsDisjoint σ X Y Z ∧
        diagram R s Z hc = diagram r s z hc ∧
        ∀ k : V → ℤ, correctedDiagram R s Z hc k = correctedDiagram r s z hc k ∧
          correctionRecord R s Z hc k = correctionRecord r s z hc k := by
  obtain ⟨ε,hε,hs⟩ := signs_radius r s z
  refine ⟨ε,hε,fun X Y Z a b c => ?_⟩
  have S := hs X Y Z a b c
  exact ⟨S.target,signs_preserve_diagram S D hc⟩

theorem eventually_diagram_eq [Finite V] {α : Type*} {l : Filter α}
    {X Y Z : α → V → ℝ} (A : Tendsto X l (𝓝 x)) (B : Tendsto Y l (𝓝 y))
    (C : Tendsto Z l (𝓝 z)) (r : Regular x y) (s : NoShort σ)
    (D : InteriorsDisjoint σ x y z) (hc : ∀ i, color (σ i) = color i) :
    ∀ᶠ a in l, ∃ R : Regular (X a) (Y a), InteriorsDisjoint σ (X a) (Y a) (Z a) ∧
      diagram R s (Z a) hc = diagram r s z hc ∧
      ∀ k : V → ℤ, correctedDiagram R s (Z a) hc k = correctedDiagram r s z hc k ∧
        correctionRecord R s (Z a) hc k = correctionRecord r s z hc k := by
  filter_upwards [eventually_signs A B C r s] with a S
  exact ⟨S.target,signs_preserve_diagram S D hc⟩

end LeanK6.Divisibility.LinkPosition
end

