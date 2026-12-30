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

public import LeanK6.ColoredSpheres.RibbonOperators.Suffix
public import LeanK6.ColoredSpheres.RibbonOperators.Loops
public import LeanK6.ColoredSpheres.RelativeHomology.HitMove

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6000

/-! §4.2. Place independent braid transports into consecutive subdisks.
A track remembers the Artin element before applying the ribbon action. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module TensorProduct InvariantIntegral
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)
local notation "P" => pieces C T
local notation "A" => multiAction C T
local notation "U" => fun p => Label.X (wordOf C p)
local notation "W" => fun p => Label.act (wordOf C p)
local notation "R" => rows C T

inductive Shifted {m : ℕ} (g : DiskBraids.Disk m) : ℕ → {n : ℕ} → DiskBraids.Disk n → Prop where
  | base : Shifted g 0 g
  | step {a n} {u : DiskBraids.Disk n} (h : Shifted g a u) : Shifted g (a+1) (up n u)

theorem shifted_tracks {m n : ℕ} {p q : List I} {f : U p ≃ₗ[k] U q} {g : DiskBraids.Disk m}
    (h : Tracks C T g f) (r : List I) (hp : p.length = m) (hn : (r++p).length = n) :
    ∃ v : DiskBraids.Disk n, Shifted g r.length v ∧
      Tracks C T v (mapJoin C (LinearEquiv.refl k (U r)) f) := by
  induction r generalizing n with
  | nil =>
    change p.length = n at hn
    have hmn : n = m := hn.symm.trans hp
    subst hmn
    refine ⟨g, .base, ?_⟩
    rwa [mapJoin_nil]
  | cons i r ih =>
    subst n
    obtain ⟨v,hv,ht⟩ := ih rfl
    refine ⟨up _ v, .step hv, ?_⟩
    rw [← inside_refl C i r, mapJoin_cons]
    exact ht.push i rfl

/-- These elements are obtained by padding the first braid on the
right, then translating the remaining braids past the first block. -/
def DiskTrack : ∀ m (i j : (P m).index) n, DiskBraids.Disk n → Prop
  | 0, i, j, n, g => shuffle n g i = j
  | m+1, i, j, n, g =>
    let p : List I := i.1
    let q : List I := j.1
    let d := (R m i.2).length
    ∃ (h : p.length ≤ n) (a : DiskBraids.Disk p.length) (b : DiskBraids.Disk d) (v : DiskBraids.Disk n),
      shuffle p.length a p = q ∧ DiskTrack m i.2 j.2 d b ∧
        Shifted b q.length v ∧ g = v * pad h a

/-- The ordinary word before imposing any disk relation. -/
def joinRows : ∀ m (i : (P m).index), (P m).leaf i ≃ₗ[k] U (R m i)
  | 0, i => LinearEquiv.refl k (U i)
  | m+1, ⟨p,i⟩ => (TensorProduct.congr (LinearEquiv.refl k (U p)) (joinRows m i)).trans
      (joinOf C p (R m i))

theorem joinRows_tmul (m : ℕ) (p : List I) (i : (P m).index)
    (x : U p) (y : (P m).leaf i) :
    joinRows C T (m+1) (p,i) (x ⊗ₜ[k] y) =
      joinOf C p (R m i) (x ⊗ₜ[k] joinRows C T m i y) := rfl

theorem joinRows_equiv (m : ℕ) (i : (P m).index) :
    Equivariant ((A m).src i) (W (R m i)) (joinRows C T m i).toLinearMap := by
  induction m with
  | zero => intro g x; rfl
  | succ m ih =>
    rcases i with ⟨p,i⟩
    have eq : Equivariant (W p) (W p) (LinearMap.id : U p →ₗ[k] U p) := fun _ _ => rfl
    intro g x
    exact (congrArg (joinOf C p (R m i))
      (pair_map (W p) (W p) ((A m).src i) (W (R m i)) LinearMap.id
        (joinRows C T m i).toLinearMap eq (ih i) g x)).trans
        (join_equiv C p (R m i) g _)

theorem diskTrack_exists (m n : ℕ) {i j : (P m).index}
    {f : (P m).leaf i ≃ₗ[k] (P m).leaf j} (hf : f ∈ (P m).moves i j)
    (hn : (R m i).length = n) :
    ∃ (v : DiskBraids.Disk n) (F : U (R m i) ≃ₗ[k] U (R m j)),
      DiskTrack C T m i j n v ∧ Tracks C T v F ∧
        ∀ x, F (joinRows C T m i x) = joinRows C T m j (f x) := by
  induction m generalizing n with
  | zero =>
    have h : Walk C T (p:=i) (q:=j) f := hf
    obtain ⟨v,hv⟩ := h.tracks hn
    exact ⟨v,f,hv.labels,hv,fun _ => rfl⟩
  | succ m ih =>
    rcases i with ⟨(p : List I),i⟩
    rcases j with ⟨(q : List I),j⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := hf
    have h : Walk C T (p:=p) (q:=q) a := ha
    obtain ⟨u,hu⟩ := h.tracks rfl
    obtain ⟨w,F,hw,hF,he⟩ := ih _ hb rfl
    change ((p : List I) ++ R m i).length = n at hn
    have hp : (p : List I).length ≤ n := by rw [← hn, List.length_append]; omega
    have hq : ((q : List I) ++ R m i).length = n := by
      rw [← hn, List.length_append, List.length_append, h.perm.length_eq]
    obtain ⟨v,hv,hg⟩ := shifted_tracks C T hF q rfl hq
    refine ⟨v * pad hp u, mapJoin C a F, ⟨hp,u,w,v,hu.labels,hw,hv,rfl⟩, ?_, ?_⟩
    · have full := (hu.suffix (R m i) hp rfl hn).cat hg
      rw [← mapJoin_cat] at full
      exact full
    · intro z
      change U p ⊗[k] (P m).leaf i at z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        change mapJoin C a F (joinOf C p (R m i) (x ⊗ₜ[k] joinRows C T m i y)) =
          joinOf C q (R m j) (a x ⊗ₜ[k] joinRows C T m j (b y))
        rw [← he]
        exact mapJoin_tmul C a F x (joinRows C T m i y)

end LeanK6.PeriodMaps.Family
end
