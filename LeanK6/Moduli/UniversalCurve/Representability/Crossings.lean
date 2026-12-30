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

public import LeanK6.Moduli.UniversalCurve.Representability.Coverage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


namespace Components
open Data.Field

variable {m : ℕ} {K R S : Type} [Field K] [CommRing R] [CommRing S]
variable (d : Data m K) (f : K →+* R) {i j k a b : Fin m}

open Data.Moving

abbrev upper (N : Edge d) : Vtx d := (Data.Field.reconstruct d).parent N

def attaching (N : Edge d) := axisValue d (upper d N) (first N.val)

def junction (N : Edge d) : Data.Curve (d.push f) :=
  component d f N.val PLine.infinity

theorem ascend (N : Edge d) : N.val.val ⊂ (upper d N).val :=
  (Data.Field.reconstruct d).parent_above N

theorem parent_le_of_lt (N : Edge d) (h : i ≠ j) (l : N.val.val ⊂ domain d i j) :
    (upper d N).val ⊆ domain d i j :=
  (Data.Field.reconstruct d).parent_le N (T:=⟨_,(fork_domain d h).vertex⟩) l

theorem glue (N : Edge d) :
    junction d f N = component d f (upper d N) (PLine.affine (f (attaching d N))) := by
  apply ext
  intro i j h
  unfold junction attaching
  by_cases l : (upper d N).val ⊆ domain d i j
  · rw [eval_at_label d f _ h l ((ascend d N).1 (first_mem N.val))]
    exact eval_strict d f N.val _ h (Finset.ssubset_of_ssubset_of_subset (ascend d N) l)
  rw [eval_outside d f _ _ h l]
  by_cases t : N.val.val ⊆ domain d i j
  · apply eval_at_infty d f _ h
    exact Classical.byContradiction fun hn =>
      l (parent_le_of_lt d N h (ssubset_of_subset_of_ne t hn))
  exact eval_outside d f N.val _ h t

theorem seen_above {V W : Vtx d} (l : V.val ⊂ W.val) (z : PLine R) :
    position d f W (component d f V z) = PLine.affine (f (axisValue d W (first V))) :=
  eval_strict d f V _ (anchors W).ne ((coordinate_domain d W).symm ▸ l)

theorem seen_outside {V W : Vtx d} (l : ¬ V.val ⊆ W.val) (z : PLine R) :
    position d f W (component d f V z) = PLine.infinity :=
  eval_outside d f V _ (anchors W).ne ((coordinate_domain d W).symm ▸ l)

theorem gaps {V W : Vtx d} (hl : ¬ V.val ⊆ W.val) (hr : ¬ W.val ⊆ V.val) :
    first V ≠ first W ∧ V.val ⊂ domain d (first V) (first W) ∧
    W.val ⊂ domain d (first V) (first W) := by
  have off : ∀ {i}, i ∈ V.val → i ∈ W.val → False := fun a b =>
    hr (((Data.Field.reconstruct d).nested V.property W.property a b).resolve_left hl)
  have h : first V ≠ first W := fun e =>
    off (first_mem V) (e.symm ▸ first_mem W)
  have F := fork_domain d h
  have l : ¬ domain d (first V) (first W) ⊆ V.val := fun r =>
    off (r F.right) (first_mem W)
  have r : ¬ domain d (first V) (first W) ⊆ W.val := fun r =>
    off (first_mem V) (r F.left)
  exact ⟨h,⟨((Data.Field.reconstruct d).nested V.property F.vertex
    (first_mem V) F.left).resolve_right l,l⟩,⟨((Data.Field.reconstruct d).nested W.property
      F.vertex (first_mem W) F.right).resolve_right r,r⟩⟩

variable [Nontrivial R] {V W : Vtx d} {z w : PLine R}

theorem comparable (e : component d f V z = component d f W w) :
    V.val ⊆ W.val ∨ W.val ⊆ V.val := by
  by_contra! ne
  obtain ⟨h,l,r⟩ := gaps d ne.1 ne.2
  have k := congrArg (eval h) e
  rw [eval_strict d f V _ h l,eval_strict d f W _ h r,(screen_zero d _ _).2,
    (screen_one d h).2,map_zero,map_one] at k
  exact zero_ne_one (PLine.affine_injective k)

theorem adjacent (l : V.val ⊂ W.val) (e : component d f V z = component d f W w) :
    ∃ N : Edge d, V = N.val ∧ W = upper d N ∧ z = PLine.infinity ∧
      w = PLine.affine (f (attaching d N)) := by
  have hv : V.val ≠ univ := fun t => l.2 (t.symm ▸ subset_univ _)
  let N : Edge d := ⟨V,hv⟩
  have t : (upper d N).val ⊆ W.val := (Data.Field.reconstruct d).parent_le N l
  have ew : W = upper d N := by
    apply Subtype.ext
    apply Subset.antisymm _ t
    by_contra hn
    have k := congrArg (position d f (upper d N)) e
    rw [seen_outside d f hn,seen_above d f (V:=V) (ascend d N)] at k
    exact PLine.affine_ne_infty _ k
  have ez : z = PLine.infinity := by
    have k := congrArg (position d f V) e
    rwa [at_component,seen_outside d f l.2] at k
  refine ⟨N,rfl,ew,ez,?_⟩
  rw [ew,ez] at e
  exact (component d f (upper d N)).injective (e.symm.trans (glue d f N))

theorem intersection (ne : V ≠ W) :
    component d f V z = component d f W w ↔
      (∃ N : Edge d, V = N.val ∧ W = upper d N ∧ z = PLine.infinity ∧
        w = PLine.affine (f (attaching d N))) ∨
      (∃ N : Edge d, W = N.val ∧ V = upper d N ∧ w = PLine.infinity ∧
        z = PLine.affine (f (attaching d N))) := by
  constructor
  · intro e
    have nv : V.val ≠ W.val := fun t => ne (Subtype.ext t)
    rcases comparable d f e with l|l
    · exact .inl (adjacent d f (ssubset_of_subset_of_ne l nv) e)
    · exact .inr (adjacent d f (ssubset_of_subset_of_ne l nv.symm) e.symm)
  · rintro (⟨N,rfl,rfl,rfl,rfl⟩|⟨N,rfl,rfl,rfl,rfl⟩)
    · exact glue d f N
    · exact (glue d f N).symm

theorem junction_injective : Function.Injective (junction d f) := by
  intro N M h
  by_contra hn
  obtain k|k := (intersection d f (V:=N.val) (W:=M.val) (fun e => hn (Subtype.ext e))).mp h
  · obtain ⟨_,_,_,_,e⟩ := k
    exact PLine.affine_ne_infty _ e.symm
  · obtain ⟨_,_,_,_,e⟩ := k
    exact PLine.affine_ne_infty _ e.symm

end Components

end LeanK6.Divisibility.RootAlgebra.Ratios
end
