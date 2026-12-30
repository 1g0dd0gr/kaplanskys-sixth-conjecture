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

public import LeanK6.ColoredSpheres.RibbonOperators.Braid
public import LeanK6.ColoredSpheres.RibbonOperators.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Correspondence between evaluated colored walks and disk braids
-/
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral
universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]

variable {I : Type w} (C : I → Label k J) {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J)

local notation "U" => fun p => Label.X (wordOf C p)
local notation "A" => fun p => Label.act (wordOf C p)

open DiskBraids

variable {m : ℕ}

theorem track_refl (m : ℕ) (p : List I) : Tracks C T (1 : DiskBraids.Disk m) (LinearEquiv.refl k (U p)) := by
  intro x; rw [map_one]; rfl

theorem track_edge (i : ℕ) {p : List I} (hp : p.length = m) :
    Tracks C T (gen m i) (edge C T i p) := by
  intro x; rw [braid_gen]; exact tag_yes C T m i hp x

variable {C T} {p q r : List I} {g h : DiskBraids.Disk m}

theorem Tracks.cat {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X}
    {u : (wordOf C q).X ≃ₗ[k] (wordOf C r).X}
    (hf : Tracks C T g f) (hu : Tracks C T h u) :
    Tracks C T (h * g) (f.trans u) := by
  intro x
  rw [map_mul,Equiv.Perm.mul_apply,hf,hu]
  rfl

theorem Tracks.inv {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X} (hf : Tracks C T g f) :
    Tracks C T g⁻¹ f.symm := by
  intro x
  rw [map_inv]
  apply (braidOf C T m g).injective
  rw [perm_apply_inverse,hf,LinearEquiv.apply_symm_apply]

theorem Tracks.unique {f u : (wordOf C p).X ≃ₗ[k] (wordOf C q).X}
    (hf : Tracks C T g f) (hu : Tracks C T g u) : f = u :=
  LinearEquiv.ext fun x => cell_inj C ((hf x).symm.trans (hu x))

theorem Tracks.labels {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X} (hf : Tracks C T g f) :
    shuffle m g p = q := by
  have aux (g : DiskBraids.Disk m) (z : Bundle C) :
      (braidOf C T m g z).1 = shuffle m g z.1 := by
    induction g using disk_induction generalizing z with
    | one => rw [map_one,map_one]; rfl
    | atom i => rw [shuffle_gen,braid_gen]; exact tag_fst C T m i z
    | mul g h ih ig => rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,ig]
    | inv g ih =>
      rw [map_inv,map_inv]
      apply (shuffle m g).injective
      rw [← ih,perm_apply_inverse,perm_apply_inverse]
  exact (aux g (cell C p 0)).symm.trans (congrArg Sigma.fst (hf 0))

variable (C T) in
theorem track_exists (g : DiskBraids.Disk m) {p q : List I} (hp : p.length = m)
    (hg : shuffle m g p = q) :
    ∃ f : U p ≃ₗ[k] U q, Tracks C T g f ∧ Walk C T f ∧
      ∀ i, Tracks C T (up m g) (inside C i f) := by
  induction g using disk_induction generalizing p q with
  | one =>
    rw [map_one,Equiv.Perm.one_apply] at hg
    subst q
    refine ⟨_,track_refl C T m p,.refl _,fun i => ?_⟩
    rw [map_one,inside_refl]; exact track_refl C T _ _
  | atom j =>
    rw [shuffle_gen,switch_apply,ite_eq_left hp] at hg
    subst q
    refine ⟨_,track_edge C T j hp,edge_walk C T _ _,fun i => ?_⟩
    rw [up_gen]
    exact track_edge C T (j+1) (p:=i::p) (by simp [hp])
  | inv g ih =>
    have hq : q.length = m := by rw [← hg,shuffle_length,hp]
    have he : shuffle m g q = p := by rw [← hg,map_inv,perm_apply_inverse]
    obtain ⟨f,hf,hw,hi⟩ := ih hq he
    refine ⟨_,hf.inv,hw.inv,fun i => ?_⟩
    rw [map_inv]; exact (hi i).inv
  | mul g h ih ig =>
    rw [map_mul,Equiv.Perm.mul_apply] at hg
    obtain ⟨f,hf,hw,hi⟩ := ig hp rfl
    obtain ⟨u,hu,hv,hj⟩ := ih ((shuffle_length h p).trans hp) hg
    refine ⟨_,hf.cat hu,hw.cat hv,fun i => ?_⟩
    rw [map_mul,inside_cat]; exact (hi i).cat (hj i)

theorem Tracks.walk {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X} (hf : Tracks C T g f)
    (hp : p.length = m) : Walk C T f := by
  obtain ⟨u,hu,hw,_⟩ := track_exists C T g hp hf.labels
  rwa [hf.unique hu]

theorem Tracks.push {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X} (hf : Tracks C T g f)
    (i : I) (hp : p.length = m) : Tracks C T (up m g) (inside C i f) := by
  obtain ⟨u,hu,_,hi⟩ := track_exists C T g hp hf.labels
  rw [hf.unique hu]; exact hi i

theorem Walk.tracks {f : (wordOf C p).X ≃ₗ[k] (wordOf C q).X} (hf : Walk C T f)
    (hp : p.length = m) : ∃ g : DiskBraids.Disk m, Tracks C T g f := by
  induction hf generalizing m with
  | refl p => exact ⟨_,track_refl C T m p⟩
  | head i j p => exact ⟨_,track_edge C T 0 hp⟩
  | @push i p q f hw ih =>
    subst m
    obtain ⟨g,hg⟩ := ih rfl
    exact ⟨_,hg.push i rfl⟩
  | inv hw ih =>
    obtain ⟨g,hg⟩ := ih (hw.perm.length_eq.trans hp)
    exact ⟨_,hg.inv⟩
  | cat hw hv ih ig =>
    obtain ⟨g,hg⟩ := ih hp
    obtain ⟨h,hh⟩ := ig (hw.perm.length_eq.symm.trans hp)
    exact ⟨_,hg.cat hh⟩

end RibbonOperators
end LeanK6.ColoredSpheres.Braid

