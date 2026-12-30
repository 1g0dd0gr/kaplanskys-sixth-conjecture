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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RecognizeFiber

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

namespace Geometry

open Components ProjectiveLine

variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable (hm : 2 ≤ m) (d : Data m K) (V W : Vtx d)

omit [Algebra ℂ K] in
theorem descends (P : Vtx d → Prop)
    (top : P ((Data.Field.reconstruct d).top hm))
    (step : ∀ N, P (upper d N) → P N.val) : ∀ V, P V := by
  intro V
  induction V using (measure (fun V : Vtx d => m - V.val.card)).wf.induction with
  | h V ih =>
    by_cases e : V.val = univ
    · exact (show V = (Data.Field.reconstruct d).top hm from Subtype.ext e).symm ▸ top
    let N : Edge d := ⟨V,e⟩
    apply step N
    apply ih
    change m - (upper d N).val.card < m - N.val.val.card
    have l := card_lt_card (ascend d N)
    have r : (upper d N).val.card ≤ m := by
      simpa using card_le_univ (upper d N).val
    omega

theorem irreducible_locus : IsIrreducible (locus hm d V) := by
  unfold locus
  rw [← Set.image_univ]
  exact (irreducible_line K).image _ (branch hm d V).left.continuous.continuousOn

theorem meets_parent (N : Edge d) :
    (locus hm d N.val ∩ locus hm d (upper d N)).Nonempty := by
  refine ⟨(node hm d N).left (IsLocalRing.closedPoint K),⟨pt PLine.infinity,rfl⟩,?_⟩
  exact ⟨pt (PLine.affine (attaching d N)),congrArg
    (fun f : space (spec K) ⟶ Geometry.curve hm d => f.left (IsLocalRing.closedPoint K))
    (node_agreement hm d N).symm⟩

variable [IsAlgClosed K]

theorem connected : PreconnectedSpace (Geometry.curve hm d).left := by
  constructor
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro U Z u z c t
  rw [Set.univ_inter,← Set.disjoint_iff_inter_eq_empty] at t
  have side (V : Vtx d) : locus hm d V ⊆ U ∨ locus hm d V ⊆ Z := by
    apply (isPreconnected_iff_subset_of_disjoint (s:=locus hm d V)).mp
      (fun X Y a b _ => (irreducible_locus hm d V).2 X Y a b) U Z u z ((Set.subset_univ _).trans c)
    rw [Set.disjoint_iff_inter_eq_empty.mp t,Set.inter_empty]
  have all (G H : Set (Geometry.curve hm d).left) (e : Disjoint G H)
      (s : ∀ V, locus hm d V ⊆ G ∨ locus hm d V ⊆ H)
      (k : locus hm d ((Data.Field.reconstruct d).top hm) ⊆ G) : Set.univ ⊆ G := by
    have step (N : Edge d) (l : locus hm d (upper d N) ⊆ G) : locus hm d N.val ⊆ G := by
      obtain ⟨x,r,b⟩ := meets_parent hm d N
      exact (s N.val).resolve_right fun p => Set.disjoint_left.mp e (l b) (p r)
    intro x _
    obtain ⟨V,l⟩ := joint hm d x
    exact descends hm d (fun W => locus hm d W ⊆ G) k step V l
  exact (side _).imp (all U Z t side) (all Z U t.symm (fun W => (side W).symm))

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
