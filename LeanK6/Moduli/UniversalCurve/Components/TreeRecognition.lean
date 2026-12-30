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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Retractions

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

namespace Lifts

variable {P : Scheme.{0}} {hm : 2 ≤ m} {d : Data m K}
variable {f : P ⟶ (Geometry.curve hm d).left} (L : Lifts hm d f)

variable [IsAlgClosed K]

theorem on_sheet {x : P} (V : Vtx d) (h : f x ∈ locus hm d V) :
    x ∈ Set.range (L.map V) := by
  obtain ⟨y,k⟩ := h
  exact ⟨y,L.bijective.1 ((L.apply_map V y).trans k)⟩

theorem fixed {x : P} (V : Vtx d) (h : f x ∈ locus hm d V) : L.around V (f x) = x := by
  obtain ⟨y,rfl⟩ := L.on_sheet V h
  exact congrArg (fun a : (line (spec K)).left ⟶ P => a y) (L.left_rule V)

theorem center_fixed {x : P} (N : Edge d) (l : f x ∈ locus hm d N.val)
    (r : f x ∈ locus hm d (upper d N)) : L.center N (f x) = x := by
  refine Eq.trans ?_ (L.fixed (upper d N) r)
  obtain ⟨y,rfl⟩ := L.on_sheet N.val l
  exact congrArg (fun a : (line (spec K)).left ⟶ P => a y) (L.to_parent N).symm

omit [IsAlgClosed K] in
theorem sheets (keep : Vtx d → Prop) (x : P) (h : x ∈ f ⁻¹ᵁ nearby hm d keep)
    (g r c : (Geometry.curve hm d).left ⟶ P)
    (t : ∀ V, keep V → Retraction.agrees f g r c (L.map V)) :
    ∃ (S : Scheme.{0}) (l : S ⟶ P), x ∈ Set.range l ∧ Retraction.agrees f g r c l := by
  obtain ⟨V,y,rfl⟩ := L.cover x
  have hv := (mem_nearby hm d keep _).mp h V ⟨y,(L.apply_map V y).symm⟩
  exact ⟨_,L.map V,⟨y,rfl⟩,t V hv⟩

include L

theorem local_data (x : P) : Nonempty (Retraction.Local f x) := by
  rcases incident hm d (f x) with ⟨V,h,k⟩|⟨N,l,r⟩
  · let keep := fun W : Vtx d => W = V
    refine ⟨⟨L.around V,L.around V,L.around V,L.fixed V h,L.fixed V h,L.fixed V h,
      f ⁻¹ᵁ nearby hm d keep,(mem_nearby hm d _ _).mpr k,
      fun y e => L.sheets keep y e _ _ _ ?_⟩⟩
    rintro W (rfl : W = V)
    exact .inl ⟨L.left_rule W,rfl⟩
  · let keep := fun W : Vtx d => W = N.val ∨ W = upper d N
    refine ⟨⟨L.around N.val,L.around (upper d N),L.center N,L.fixed _ l,L.fixed _ r,
      L.center_fixed N l r,f ⁻¹ᵁ nearby hm d keep,
      (mem_nearby hm d _ _).mpr (fun W => no_third hm d W N l r),
      fun y e => L.sheets keep y e _ _ _ ?_⟩⟩
    intro W k
    rcases k with rfl | rfl
    · exact .inl ⟨L.left_rule _,L.to_parent N⟩
    · exact .inr ⟨L.left_rule _,L.to_child N⟩

theorem isIso [IsProper f] [AlgebraicGeometry.IsReduced P] : IsIso f := by
  have := reduced hm d
  exact Retraction.isIso f L.bijective L.local_data

end Lifts

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
