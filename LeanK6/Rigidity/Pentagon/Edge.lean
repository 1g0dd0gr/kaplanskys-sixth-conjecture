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

public import LeanK6.Rigidity.Pentagon.Leaves
public import LeanK6.Rigidity.Pentagon.Restriction
public import LeanK6.Rigidity.Pentagon.Shift
public import LeanK6.Rigidity.Pentagon.Vary
public import LeanK6.Rigidity.Pentagon.Pullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms.Refinement
open LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain Pentagon
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.ColoredSpheres.Bar
open LeanK6.Statements.Boundary LeanK6.TraceBounds.AntipodeTrace Unpack
open DiskBraids DiskBraids.Cable Moduli BoundaryRigidity
open scoped unitInterval TensorProduct CategoryTheory.Prod

local notation "h₃" => (by decide : 2 ≤ 3)
local notation "h₄" => (by decide : 2 ≤ 4)
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {ι : Type} [DecidableEq ι] {C : ι → Label ℂ J} {T : Crossing ℂ J} {p : List ι}
  {G : Type} [Group G]
  {u : Period ℂ G (Dual ℂ (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u} {r : ℕ} [NeZero r] (D : DiskLaw law r)
  (sem : Semisimple (u.T.comp D.disk))
variable {i : (pieces C T 4).index} (hi : hits C T 4 (tally p) i)
local notation "M₃" => RibbonOperators.merge C T i
local notation "H" => merge_hits C T i hi
local notation "W" => invSpace (Action.src (multiAction C T 4) i)
local notation "Ω₃" => stack r h₃
local notation "Ω₄" => stack r h₄
local notation "K" => chambers r
local notation "q₅" => quotientMap C T 4 i
local notation "q₄" => fun b => quotientMap C T 3 (M₃ b)

include sem in
theorem same_tree (b : Fin 5) (c : Arrival C T p 3 (M₃ b))
    (d : Graft.Arrangement (cut C T 4 i) 4 r) :
    ∃ a : Graft.Arrangement (cut C T 3 (M₃ b)) 3 r, ∀ (x : Labelled 3 r) (v : (Ω₃).K.E),
      applied u (orderedMark D c) (centralSlice h₃ (H b) a.parameters) x v =
      applied u (orderedMark D (assemble hi b c)) (centralSlice h₄ hi d.parameters)
        ((side r b).lift x) ((side r b).direction x v) := by
  let F := centralSlice h₄ hi d.parameters
  by_cases hb : b.val = 4
  · obtain rfl : b = 4 := Fin.ext hb
    let c' := assemble hi 4 c
    let F' := centralSlice h₄ (shifted_hits hi) (shifted d).parameters
    let a := adjusted (shifted_hits hi) (shifted d) 0
    refine ⟨a,fun x v => ?_⟩
    have e : centralSlice h₃ (H 4) a.parameters =
        ((side r 0).comp F').change (merged (shifted_hits hi) 0) :=
      same_slice (shifted_hits hi) (shifted d) 0
    have eq (g : Twisted 3 r) :
        orderedMark D c (centralHom (shifted_hits hi) r (route r 0 g)) =
          orderedMark D c' (centralHom hi r (route r 4 g)) := by
      have z := DFunLike.congr_fun (merged (r:=r) (shifted_hits hi) 0) g
      exact (congrArg (orderedMark D c) z).trans (assemble_last D hi c g).symm
    rw [e]
    exact (applied_change u (orderedMark D c) ((side r 0).comp F')
      (merged (shifted_hits hi) 0) x v).trans
      ((applied_relabel u (orderedMark D c) (ordered_semisimple D sem c) ((side r 0).comp F')
        (orderedMark D c') (ordered_semisimple D sem c') ((side r 4).comp F) eq x v).trans
        (applied_comp u _ (ordered_semisimple D sem c') (side r 4) F x v))
  · obtain ⟨b,rfl⟩ : ∃ k : Fin 4, b = k.castSucc := ⟨⟨b.val,by omega⟩,Fin.ext rfl⟩
    refine ⟨adjusted hi d b,fun x v => ?_⟩
    rw [same_slice,assemble_mark D hi b c]
    exact (applied_change u (orderedMark D c) ((side r b.castSucc).comp F) (merged hi b) x v).trans
      (applied_comp u (orderedMark D c) (ordered_semisimple D sem c) _ _ x v)

variable {D hi} (b : Fin 5) (A : Block D (by decide : 2 ≤ 3) (merge_hits C T i hi b))
    (B : Block D (by decide : 2 ≤ 4) hi)

include sem in
theorem on_leaves (d : Graft.Arrangement (cut C T 4 i) 4 r)
    {d₀ : Complements C T 4 i r} (γ : d₀ ⟶ d.parameters)
    (x : Labelled 3 r) (v : (Ω₃).K.E) (w : W) :
    letI := fiber_finite (C := C) (T := T) (p := p) 3 (H b)
    letI := fiber_finite (C := C) (T := T) (p := p) 4 hi
    Tangent.differential Ω₃ ((Ω₃).form A.ρ A.a) x v
      (((q₄) b).rangeRestrict (RibbonOperators.glue C T i b w)) =
      Tangent.pullForm (side r b).chart (s := Ω₃) (t := Ω₄) (side r b).hol
        ((Ω₄).form B.ρ B.a) x v ((q₅).rangeRestrict w) := by
  have := fiber_finite (C := C) (T := T) (p := p) 3 (H b)
  have := fiber_finite (C := C) (T := T) (p := p) 4 hi
  let c := anchorOf (C := C) (T := T) (p := p) 3 (H b)
  let F := (centralFamily h₄ hi r).slice d.parameters
  obtain ⟨a,hE⟩ := same_tree D sem hi b c d
  let E := (centralFamily h₃ (H b) r).slice a.parameters
  have hs := evaluate sem c A E (transport sem c A a.vary) x v (RibbonOperators.glue C T i b w)
  have ht := evaluate sem (assemble hi b c) B F (transport sem (assemble hi b c) B γ)
    ((side r b).lift x) ((side r b).direction x v) w
  refine hs.trans (Eq.trans ?_ ht.symm)
  exact (congrArg (fun η => η (c.fiber (RibbonOperators.glue C T i b w))) (hE x v)).trans
    (congrArg (fun z => applied u (orderedMark D (assemble hi b c)) F
      ((side r b).lift x) ((side r b).direction x v) z) (assemble_fiber hi b c w).symm)

end LeanK6.Divisibility.RootForms.Refinement
end
