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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.OnStalks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 60000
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

variable [IsAlgClosed K]

theorem shared (hne : V ≠ W) {x : (Geometry.curve hm d).left}
    (v : x ∈ locus hm d V) (w : x ∈ locus hm d W) : Adjacent d V W :=
  Classical.byContradiction fun e => Set.disjoint_left.mp (separate hm d V W hne e) v w

theorem no_third (N : Edge d) {x : (Geometry.curve hm d).left}
    (l : x ∈ locus hm d N.val) (r : x ∈ locus hm d (upper d N))
    (v : x ∈ locus hm d V) : V = N.val ∨ V = upper d N := by
  by_contra! h
  rcases shared hm d V N.val h.1 v l with ⟨M,t,a⟩|⟨M,t,a⟩
  · have k : V.val ⊂ N.val.val := by rw [t,a]; exact ascend d M
    rcases shared hm d V (upper d N) h.2 v r with ⟨P,b,j⟩|⟨P,b,j⟩
    · have e : P = M := Subtype.ext (b.symm.trans t)
      have u : (upper d N).val = N.val.val :=
        congrArg Subtype.val ((j.trans (congrArg (upper d) e)).trans a.symm)
      exact (ascend d N).2 u.subset
    · have u : (upper d N).val ⊂ V.val := by rw [b,j]; exact ascend d P
      exact (ascend d N).2 (u.1.trans k.1)
  · have t' : N = M := Subtype.ext t
    exact h.2 (a.trans (congrArg (upper d) t'.symm))

theorem incident (x : (Geometry.curve hm d).left) :
    (∃ V, x ∈ locus hm d V ∧ ∀ W, x ∈ locus hm d W → W = V) ∨
      ∃ N, x ∈ locus hm d N.val ∧ x ∈ locus hm d (upper d N) := by
  obtain ⟨V,l⟩ := joint hm d x
  by_cases e : ∀ W, x ∈ locus hm d W → W = V
  · exact .inl ⟨V,l,e⟩
  push Not at e
  obtain ⟨W,r,k⟩ := e
  rcases shared hm d W V k r l with ⟨N,rfl,rfl⟩|⟨N,rfl,rfl⟩
  · exact .inr ⟨N,r,l⟩
  · exact .inr ⟨N,l,r⟩

omit [IsAlgClosed K] in
def nearby (keep : Vtx d → Prop) : (Geometry.curve hm d).left.Opens :=
  ⟨(⋃ j : {V // ¬ keep V}, locus hm d j.val)ᶜ,
    (isClosed_iUnion_of_finite (fun j : {V : Vtx d // ¬ keep V} => isClosed_locus hm d j.val)).isOpen_compl⟩

omit [IsAlgClosed K] in
theorem mem_nearby (keep : Vtx d → Prop) (x : (Geometry.curve hm d).left) :
    x ∈ nearby hm d keep ↔ ∀ W, x ∈ locus hm d W → keep W := by
  constructor
  · intro h W k
    exact Classical.byContradiction fun u => h (Set.mem_iUnion.mpr ⟨⟨W,u⟩,k⟩)
  · intro h e
    obtain ⟨W,k⟩ := Set.mem_iUnion.mp e
    exact W.property (h W.val k)

end Geometry

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
