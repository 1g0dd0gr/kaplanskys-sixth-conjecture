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

public import LeanK6.Rigidity.SphereActions.Holomorphic
public import LeanK6.Rigidity.SphereActions.Rim
public import LeanK6.Rigidity.SphereActions.Refine
public import LeanK6.Rigidity.HarmonicForms.Canonical
public import LeanK6.ColoredSpheres.Cabling.Moduli

@[expose] public section

set_option autoImplicit false

/-! §§4.1–4.2. The spaces of twisted stable spheres exist, with their
Kähler structures, the algebraic clutching maps, the relabelling of the
marks, and the real chamber of the four-pointed sphere. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter Metric
open scoped ContDiff
open Harmonic Harmonic.Line
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r]

instance : Nonempty (Labelled m r) := ⟨Labelled.param r (Univ.base m)⟩

theorem twisted_moves (hm : 2 ≤ m) : (immersed (r := r) hm).Moves (Twisted m r) := fun g => by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ g
  obtain ⟨σ,u,hu,mv⟩ := slope_braid r x.1.val
  exact ⟨σ,u,hu,fun i p => mv i p.proj⟩

/-- The Kähler structure of the space of labelled stable spheres. -/
def kahler (hm : 2 ≤ m) : Elliptic.ClosedHermitianForm (Twisted m r) (Labelled m r) :=
  (immersed hm).kahler (twisted_moves hm) (fun _ hK => twisted_proper hK) (twisted_cocompact m r)

variable (r) in
/-- The structure on the universal cover of the stack of stable spheres. -/
def stack (hm : 2 ≤ m) : Model ⟨Twisted m r,Labelled m r⟩ := ⟨kahler hm,inferInstance⟩

/-- The ratios are holomorphic near the centre of a normal chart. -/
theorem slope_holo (hm : 2 ≤ m) (p : Labelled m r) (i : Fin m × Fin m × Fin m) :
    Holo (fun z => slope i ((kahler hm).c p z)) 0 :=
  ((immersed hm).normal p).holo 0 (mem_ball_self ((immersed hm).normal p).pos) i

theorem glue_hol {t s n a : ℕ} (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Elliptic.ClosedHermitianForm.Hol ((stack r ht).prod (stack r hs)).K (stack r hn).K
      fun x : Labelled t r × Labelled s r => J.glue x.1 x.2 := by
  refine Immersed.hol_of (S := immersed hn) (twisted_moves hn) (fun _ hK => twisted_proper hK)
    (twisted_cocompact n r) _ J.glue_continuous fun p i => ?_
  let G₁ := (kahler (r := r) ht).E
  let G₂ := (kahler (r := r) hs).E
  have h₁ (j) : Holo (fun z : Elliptic.Two G₁ G₂ => slope j ((kahler ht).c p.1 (Elliptic.pr₁ G₁ G₂ z))) 0 :=
    Holo.comp (f := fun z => slope j ((kahler ht).c p.1 z)) (φ := fun z => Elliptic.pr₁ G₁ G₂ z)
      (by rw [map_zero]; exact slope_holo ht p.1 j) (Elliptic.pr₁ G₁ G₂).contDiff.contDiffAt
  have h₂ (j) : Holo (fun z : Elliptic.Two G₁ G₂ => slope j ((kahler hs).c p.2 (Elliptic.pr₂ G₁ G₂ z))) 0 :=
    Holo.comp (f := fun z => slope j ((kahler hs).c p.2 z)) (φ := fun z => Elliptic.pr₂ G₁ G₂ z)
      (by rw [map_zero]; exact slope_holo hs p.2 j) (Elliptic.pr₂ G₁ G₂).contDiff.contDiffAt
  have eq (x : Labelled t r × Labelled s r) : slope i (J.glue x.1 x.2) =
      J.ratio x.1.proj.val x.2.proj.val i.1 i.2.1 i.2.2 :=
    congrArg (fun y : Stable n r => y.val i.1 i.2.1 i.2.2) (J.glue_proj x.1 x.2)
  obtain ⟨i,j,k⟩ := i
  by_cases c₁ : i ∈ run n a s ∧ k ∈ run n a s
  · by_cases c₂ : j ∈ run n a s
    · refine (h₂ (J.into i,J.into j,J.into k)).congr (Eventually.of_forall fun z => ?_)
      refine (eq _).trans ?_
      unfold Join.ratio
      rw [ite_eq_left c₁,ite_eq_left c₂]; rfl
    · by_cases c₃ : i = k
      · refine (holo_const ((0 : ℂ) : OnePoint ℂ) _).congr (Eventually.of_forall fun z => ?_)
        refine (eq _).trans ?_
        unfold Join.ratio
        rw [ite_eq_left c₁,ite_eq_right c₂,ite_eq_left c₃]
      · refine (holo_const OnePoint.infty _).congr (Eventually.of_forall fun z => ?_)
        refine (eq _).trans ?_
        unfold Join.ratio
        rw [ite_eq_left c₁,ite_eq_right c₂,ite_eq_right c₃]
  · refine (h₁ (J.out i,J.out j,J.out k)).congr (Eventually.of_forall fun z => ?_)
    refine (eq _).trans ?_
    unfold Join.ratio
    rw [ite_eq_right c₁]; rfl

theorem move_hol (c : Disk m) (hm : 2 ≤ m) : Elliptic.ClosedHermitianForm.Hol (stack r hm).K (stack r hm).K
    fun p : Labelled m r => c • p := by
  obtain ⟨σ,u,-,mv⟩ := slope_braid r c
  refine Immersed.hol_of (S := immersed hm) (twisted_moves hm) (fun _ hK => twisted_proper hK)
    (twisted_cocompact m r) _
    (continuous_const_smul c : Continuous fun p : Labelled m r => c • p) fun p i => ?_
  exact ((slope_holo hm p (σ i)).scale (u i)).congr (Eventually.of_forall fun z => mv i _)

theorem turnover_hol (hm : 2 ≤ m) : Elliptic.ClosedHermitianForm.Hol (stack r hm).K (stack r hm).K
    (turnover (m := m) (r := r)) := by
  refine Immersed.hol_of (S := immersed hm) (twisted_moves hm) (fun _ hK => twisted_proper hK)
    (twisted_cocompact m r) _ turnover_continuous fun p i => ?_
  exact (slope_holo hm p (i.1.rev,i.2.1.rev,i.2.2.rev)).congr (Eventually.of_forall fun z =>
    congrArg (fun y : Stable m r => y.val i.1 i.2.1 i.2.2) (turnover_proj _))

section Spheres
variable (r)

open Classical in
/-- Clutching, for all numbers of marks. -/
def glued {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (x : Labelled t r) (y : Labelled s r) :
    Labelled n r := if h : 1 ≤ s then (Join.mk e ha h).glue x y else Classical.arbitrary _

theorem glued_eq {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s) :
    glued r e ha = (Join.mk e ha hs).glue := by
  funext x y; exact dite_eq_left hs

/-- The spaces of twisted stable spheres. -/
def spheres : TwistedSpheres theory r where
  X m := Labelled m r
  act _ := Labelled.twistedAction
  str _ hm := stack r hm
  point := lifted (pair r)
  single _ := Subsingleton.elim _ _
  glue := glued r
  glue_act e ha hs g k x y := by
    rw [glued_eq r e ha hs]; exact (Join.mk e ha hs).glue_act g k x y
  glue_alg e ha ht hs hn := by
    change Elliptic.ClosedHermitianForm.Hol ((stack r ht).prod (stack r hs)).K (stack r hn).K
      fun x => glued r e ha x.1 x.2
    rw [glued_eq r e ha (by omega)]
    exact glue_hol _ ht hs hn
  nested {t s u m l n a b} e₁ e₂ e₃ e₄ ha hb hab hu x y z := by
    rw [glued_eq r e₄ ha (by omega),glued_eq r e₃ hb hu,glued_eq r e₂ hab hu,
      glued_eq r e₁ ha (by omega)]
    exact Join.glue_nested _ _ _ _ x y z
  disjoint {t s u m l n a b c} e₁ e₂ e₃ e₄ ha hb ham hc hab hcb hs hu x y z := by
    rw [glued_eq r e₂ ham hu,glued_eq r e₁ hb hs,glued_eq r e₄ hc hs,glued_eq r e₃ ha hu]
    exact Join.glue_disjoint _ _ _ _ hab hcb x y z
  move c x := c • x
  move_act := Labelled.move_smul
  move_alg c hm := move_hol c hm

/-- The real chamber of the four-pointed sphere. -/
def chambers : RealChambers (spheres r) where
  rot := turnover (m := 3) (r := r)
  rot_act := turnover_act
  rot_alg := turnover_hol (by omega)
  chamber t := (lifted (edge r t) : Labelled 3 r)
  chamber_zero := by
    change lifted (edge r 0) = glued r join_right.sum join_right.mark (lifted (pair r)) (lifted (pair r))
    rw [glued_eq r _ _ join_right.one,Join.glue_lifted _ pair_chamber pair_chamber,edge_zero]
  chamber_one := by
    change lifted (edge r 1) = glued r join_left.sum join_left.mark (lifted (pair r)) (lifted (pair r))
    rw [glued_eq r _ _ join_left.one,Join.glue_lifted _ pair_chamber pair_chamber,edge_one]
  chamber_rot t := by
    change turnover (lifted (edge r (unitInterval.symm t))) = lifted (edge r t)
    rw [turnover_lifted (edge_chamber _),edge_mirror]
end Spheres

end LeanK6.PeriodMaps.Spheres
end
