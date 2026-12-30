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

public import LeanK6.Moduli.Stacks.GeneralForms.Slices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {A B D : Orbifold.Atlas}


variable {I J : Type*} {P : I → Test A.Orb} {Q : J → Test B.Orb}

namespace Tested

variable {E : LocalSystem A.Orb} {b c : E.Z} (h : Tested P E b) (k : Tested P E c)

include h k in
theorem add : Tested P E (b+c) := by
  refine ⟨?_,fun i => ?_⟩
  · intro x y g
    change b.val _ _ (A.jump g) + c.val _ _ (A.jump g) = 0
    rw [h.1,k.1,add_zero]
  · unfold Test.Harmonic
    rw [map_add,Probe.harmonic_eq _ _ _ (h.2 i),Probe.harmonic_eq _ _ _ (k.2 i),← map_add]
    exact Probe.harmonic_lift _ _ _ _

include h in
theorem smul (a : ℂ) : Tested P E (a • b) := by
  refine ⟨?_,fun i => ?_⟩
  · intro x y g
    change a • b.val _ _ (A.jump g) = 0
    rw [h.1,smul_zero]
  · unfold Test.Harmonic
    rw [map_smul,Probe.harmonic_eq _ _ _ (h.2 i),← map_smul]
    exact Probe.harmonic_lift _ _ _ _

include h k in
theorem unique (s : Spans P) (e : E.classOf b = E.classOf c) : b = c := by
  let T : E.Flat E := ⟨fun _ => LinearMap.id,fun _ _ => rfl⟩
  exact test_equivariance P s c b k.1 h.1 k.2 h.2 T e.symm

end Tested

def DetectsLoops (P : I → Test A.Orb) : Prop :=
  ∀ x : A.Orb, ∃ i, ∃ p : Point (P i).model, (P i).map.obj p = x ∧
    Function.Surjective ((P i).map.mapVertexGroup p)

theorem Tested.semisimple {E : LocalSystem A.Orb} {b : E.Z} (h : Tested P E b)
    (s : DetectsLoops P) : E.Semisimple := by
  intro x
  obtain ⟨i,p,rfl,onto⟩ := s x
  intro W hW
  obtain ⟨U,c,hU⟩ := (h.2 i).semisimple p W (fun g => hW ((P i).map.map g))
  refine ⟨U,c,fun g => ?_⟩
  obtain ⟨g,rfl⟩ := onto g
  exact hU g

structure Existence (P : I → Test A.Orb) : Prop where
  spans : Spans P
  exists_form : ∀ E : LocalSystem A.Orb, E.Semisimple → ∀ c : E.H,
    ∃ b : E.Z, Tested P E b ∧ E.classOf b = c

namespace Existence

variable (H : Existence P) (E : LocalSystem A.Orb) (ss : E.Semisimple) (c : E.H)

def select := (H.exists_form E ss c).choose

theorem harmonic : Tested P E (H.select E ss c) := (H.exists_form E ss c).choose_spec.1

theorem represents : E.classOf (H.select E ss c) = c := (H.exists_form E ss c).choose_spec.2

def canonical : Representatives A.Orb where
  lift E ss := {
    toFun := H.select E ss
    map_add' z w := (H.harmonic E ss (z+w)).unique ((H.harmonic E ss z).add (H.harmonic E ss w))
      H.spans (by rw [map_add,H.represents,H.represents,H.represents])
    map_smul' a z := (H.harmonic E ss (a • z)).unique ((H.harmonic E ss z).smul a)
      H.spans (by rw [map_smul,H.represents,H.represents]; rfl) }
  represents := H.represents
  natural {_ L} T ss tt c := test_equivariance P H.spans _ _ (H.harmonic _ ss c).1
    (H.harmonic L tt _).1 (H.harmonic _ ss c).2 (H.harmonic L tt _).2 T
    (by rw [H.represents,H.represents])

theorem admissible (K : Existence Q) (s : DetectsLoops P) (F : A.Map B) (hf : StackHol P Q F) :
    H.canonical.Admissible K.canonical F.induced where
  semisimple E ss := (stack_pull P Q E _ (K.harmonic E ss 0) F hf).semisimple s
  pull E ss c := by
    have u := stack_pull P Q E _ (K.harmonic E ss c) F hf
    have k := u.semisimple s
    exact (H.harmonic _ k _).unique u H.spans
      ((H.represents _ k _).trans (congrArg (E.pullH F.induced) (K.represents E ss c).symm))

end Existence


end LeanK6.Divisibility.GeneralForms
end
