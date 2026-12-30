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

public import LeanK6.Rigidity.Cohomology.FlabbyBasic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Flabby abelian sheaves on a topological space. A partial lift of a section in a short
exact sequence extends to a lift on the whole open set when the kernel is flabby.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X : Type u} [TopologicalSpace X]

namespace Lift

variable {I Q : Sh X} {U : Opens X}

structure Partial (p : I ⟶ Q) (t : Sec Q U) where
  dom : Opens X
  sub : dom ≤ U
  sec : Sec I dom
  eqn : p.hom.app (op dom) sec = res Q sub t

variable {p : I ⟶ Q} {t : Sec Q U}

instance : PartialOrder (Partial p t) where
  le a b := ∃ h : a.dom ≤ b.dom, res I h b.sec = a.sec
  le_refl a := ⟨le_rfl, res_id _ _⟩
  le_trans := by
    rintro a b c ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨h.trans k, (res_res I h k _).symm.trans ((congrArg (res I h) k').trans h')⟩
  le_antisymm := by
    rintro ⟨V, a, s, hs⟩ ⟨W, b, u, hu⟩ ⟨h, h'⟩ ⟨k, _⟩
    have e : V = W := le_antisymm h k
    subst W
    have es : u = s := (res_id I u).symm.trans h'
    subst u
    rfl

def Match (a b : Partial p t) : Prop :=
  ∀ (V : Opens X) (h : V ≤ a.dom) (k : V ≤ b.dom), res I h a.sec = res I k b.sec

theorem Match.symm {a b : Partial p t} (h : Match a b) : Match b a :=
  fun _ _ _ => (h _ _ _).symm

theorem match_of_le {a b : Partial p t} (h : a ≤ b) : Match a b := by
  obtain ⟨e, he⟩ := h
  intro W h₁ h₂
  rw [← he, res_res]

theorem extend {A : Type u} (a : A → Partial p t) (h : ∀ i j, Match (a i) (a j)) :
    ∃ m : Partial p t, ∀ i, a i ≤ m := by
  let V (i : A) := (a i).dom
  let v (i : A) : Sec I (V i) := (a i).sec
  let b : iSup V ≤ U := iSup_le fun i => (a i).sub
  let k (i : A) := homOfLE (le_iSup V i)
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X)
    (C := AddCommGrpCat.{u}) I V (iSup V) k le_rfl v
    (fun i j => h i j _ inf_le_left inf_le_right)
  have e : p.hom.app (op (iSup V)) s = res Q b t := by
    apply TopCat.Sheaf.eq_of_locally_eq' (X := TopCat.of X) (C := AddCommGrpCat.{u})
      Q V (iSup V) k le_rfl
    intro i
    change res Q (le_iSup V i) (p.hom.app (op (iSup V)) s) =
      res Q (le_iSup V i) (res Q b t)
    have e' : res I (le_iSup V i) s = (a i).sec := hs i
    rw [res_map, e', res_res, (a i).eqn]
  exact ⟨⟨iSup V, b, s, e⟩, fun i => ⟨le_iSup V i, hs i⟩⟩

theorem maximal (p : I ⟶ Q) (t : Sec Q U) : ∃ m : Partial p t, IsMax m := by
  apply zorn_le
  intro c hc
  obtain ⟨m, hm⟩ := extend (Subtype.val : c → Partial p t)
    (fun i j => (hc.total i.property j.property).elim match_of_le
      fun e => (match_of_le e).symm)
  exact ⟨m, fun a ha => hm ⟨a, ha⟩⟩

theorem le_of_match {a b : Partial p t} (ha : IsMax a) (h : Match a b) : b ≤ a := by
  let u : ULift.{u} Bool → Partial p t := fun i => if i.down then a else b
  have hu (i j : ULift.{u} Bool) : Match (u i) (u j) := by
    unfold u
    split_ifs
    · exact match_of_le le_rfl
    · exact h
    · exact h.symm
    · exact match_of_le le_rfl
  obtain ⟨m, hm⟩ := extend u hu
  exact le_trans (hm (ULift.up false)) (ha (hm (ULift.up true)))

end Lift

variable {S : ShortComplex (Sh X)}

theorem flabby_lift (h : S.ShortExact) (fl : Flabby S.X₁) (U : Opens X) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro t
  letI := h.epi_g
  obtain ⟨a, ha⟩ := Lift.maximal S.g t
  have sub : U ≤ a.dom := by
    intro x hx
    obtain ⟨W, hw, k, w, e⟩ := epi_local_lift S.g t x hx
    let z : Sec S.X₂ (a.dom ⊓ W) :=
      res S.X₂ inf_le_left a.sec - res S.X₂ inf_le_right w
    have hz : S.g.hom.app (op (a.dom ⊓ W)) z = 0 := by
      unfold z
      rw [map_sub, ← res_map, ← res_map, a.eqn, e, res_res, res_res, sub_self]
    obtain ⟨d, hd⟩ := exact_sections h _ z hz
    obtain ⟨u, hu⟩ := fl inf_le_right d
    let w' := w + S.f.hom.app (op W) u
    have hw' : S.g.hom.app (op W) w' = res S.X₃ k t := by
      have h0 : S.g.hom.app (op W) (S.f.hom.app (op W) u) = 0 :=
        ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app (op W)) S.zero) u
      unfold w'
      rw [map_add, e, h0, add_zero]
    let b : Lift.Partial S.g t := ⟨W, k, w', hw'⟩
    have matching : Lift.Match a b := by
      have h' : res S.X₂ inf_le_left a.sec = res S.X₂ inf_le_right w' := by
        unfold w'
        rw [map_add, res_map, hu, hd]
        exact (add_sub_cancel _ _).symm
      intro V e₁ e₂
      have r := congrArg (res S.X₂ (le_inf e₁ (show V ≤ W from e₂))) h'
      rw [res_res, res_res] at r
      exact r
    obtain ⟨k', _⟩ := Lift.le_of_match ha matching
    exact k' hw
  refine ⟨res S.X₂ sub a.sec, ?_⟩
  rw [← res_map, a.eqn, res_res]
  exact res_id _ _

theorem flabby_quotient (h : S.ShortExact) (f : Flabby S.X₁) (g : Flabby S.X₂) :
    Flabby S.X₃ := by
  intro U V k t
  obtain ⟨u, rfl⟩ := flabby_lift h f U t
  obtain ⟨v, rfl⟩ := g k u
  exact ⟨S.g.hom.app (op V) v, res_map S.g k v⟩


def AcyclicOn (F : Sh X) (U : Opens X) (n : ℕ) : Prop :=
  ∀ e : Ext (FreeOpen U) F (n + 1), e = 0

theorem flabby_acyclic (F : Sh X) (hf : Flabby F) (U : Opens X) (n : ℕ) :
    AcyclicOn F U n := by
  induction n generalizing F with
  | zero =>
    intro e
    let i := Injective.ι F
    let h := cokernelExact i
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ (FreeOpen U) h e
      (Ext.eq_zero_of_injective (n := 0) _) (zero_add 1)
    let f := Ext.homEquiv₀ x
    obtain ⟨s, hs⟩ := flabby_lift h hf U (openEquiv U _ f)
    have he : (openEquiv U _).symm s ≫ (cokernelSeq i).g = Ext.homEquiv₀ x := by
      apply (openEquiv U _).injective
      rw [openEquiv_natural, Equiv.apply_symm_apply]
      exact hs
    rw [← Ext.mk₀_homEquiv₀_apply x, ← he, ← Ext.mk₀_comp_mk₀_assoc,
      h.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    intro e
    let i := Injective.ι F
    let h := cokernelExact i
    obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₁ (FreeOpen U) h e
      (Ext.eq_zero_of_injective (n := n + 1) _) rfl
    rw [ih _ (flabby_quotient h hf (injective_flabby _)) x, Ext.zero_comp]

end LeanK6.PeriodMaps.Sphere.Geo.Derived
