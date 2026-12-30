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

public import LeanK6.ColoredSpheres.Cabling.Conjugate
public import LeanK6.Rigidity.PeriodMaps.FrameTrack
public import LeanK6.ColoredSpheres.RelativeHomology.Bundle

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-! §4.2. The cuts of a word between its lists of leaves. A braid which
moves the leaves of each list among themselves does not move the disks
of the lists, so it fixes the twists about consecutive lists. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators

section Fixing
variable {t n r : ℕ} {β : ℕ → ℕ}

/-- The braids whose crossings avoid the given cuts. -/
def Blockwise (β : ℕ → ℕ) (t n : ℕ) : Subgroup (Disk n) :=
  Subgroup.closure {g | ∃ x, (∀ k, k ≤ t → x+1 ≠ β k) ∧ g = gen n x}

theorem Blockwise.gen_mem {x : ℕ} (h : ∀ k, k ≤ t → x+1 ≠ β k) : gen n x ∈ Blockwise β t n :=
  Subgroup.subset_closure ⟨x,h,rfl⟩

theorem Blockwise.mono {t' : ℕ} {v : Disk n} (hv : v ∈ Blockwise β (t+t') n) : v ∈ Blockwise β t n := by
  refine Subgroup.closure_mono ?_ hv
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,fun k hk => hx k (by omega),rfl⟩

/-- A braid within the blocks fixes the twists about consecutive blocks. -/
theorem Blockwise.fix {v : Disk n} (hv : v ∈ Blockwise β t n) {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t)
    (hab : β a ≤ β b) (hn : β b ≤ n) :
    conjDisk r v (geo r n (β a) (β b)) = geo r n (β a) (β b) := by
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    have h₁ := hx a ha
    have h₂ := hx b hb
    exact conj_gen_geo hab hn (by omega)
  | one => rw [conjDisk_one]; rfl
  | mul x y _ _ hx hy => rw [conjDisk_mul,MonoidHom.comp_apply,hy,hx]
  | inv x _ hx =>
    have e := DFunLike.congr_fun (conjDisk_inv_left (r := r) x) (geo r n (β a) (β b))
    rw [MonoidHom.comp_apply,hx] at e
    exact e

theorem Blockwise.band {v : Disk n} (hv : v ∈ Blockwise β t n) (h : Cuts β t n) :
    (conjDisk r v).comp (Cable.band r h) = Cable.band r h := by
  apply hom_ext
  intro a b hab hb
  rw [MonoidHom.comp_apply,band_geo h hab hb]
  exact Blockwise.fix hv (by omega) hb (h.mono a b hab hb).le ((h.le hb le_rfl).trans h.last)

theorem band_congr {γ : ℕ → ℕ} (h : Cuts β t n) (h' : Cuts γ t n) (e : ∀ k, k ≤ t → β k = γ k) :
    Cable.band r h = Cable.band r h' := by
  apply hom_ext
  intro a b hab hb
  rw [band_geo h hab hb,band_geo h' hab hb,e a (by omega),e b hb]

theorem Blockwise.up {β' : ℕ → ℕ} {d a : ℕ} {b : Disk d} {v : Disk n}
    (hs : Shifted b a v) (hb : b ∈ Blockwise β t d) (e : ∀ k, k ≤ t → β' (k+1) = a + β k)
    (z : β' 0 = 0) : v ∈ Blockwise β' (t+1) n := by
  have key : ∀ (a : ℕ) {n : ℕ} {v : Disk n}, Shifted b a v →
      v ∈ Subgroup.closure {g | ∃ x, (∀ k, k ≤ t → x+1 ≠ a + β k) ∧ g = gen n x} := by
    intro a n v hs
    induction hs with
    | base =>
      simp only [Nat.zero_add]
      exact hb
    | @step a n u _ ih =>
      have le : Subgroup.closure {g | ∃ x, (∀ k, k ≤ t → x+1 ≠ a + β k) ∧ g = gen n x} ≤
          (Subgroup.closure {g | ∃ x, (∀ k, k ≤ t → x+1 ≠ a+1 + β k) ∧ g = gen (n+1) x}).comap
            (DiskBraids.up n) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨x,hx,rfl⟩
        refine Subgroup.subset_closure ⟨x+1,fun k hk e => hx k hk (by omega),up_gen n x⟩
      exact le ih
  refine (Subgroup.closure_mono ?_) (key a hs)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x,fun k hk => ?_,rfl⟩
  cases k with
  | zero => rw [z]; omega
  | succ k => rw [e k (by omega)]; exact hx k (by omega)

theorem Shifted.size {d a : ℕ} {b : Disk d} {v : Disk n} (hs : Shifted b a v) : n = d+a := by
  induction hs with
  | base => rfl
  | step _ ih => omega

theorem Blockwise.pad {l : ℕ} (h : l ≤ n) (a : Disk l) (z : β 0 = 0)
    (e : ∀ k, k ≤ t → l ≤ β (k+1)) : DiskBraids.pad h a ∈ Blockwise β (t+1) n := by
  induction a using disk_induction with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | atom i =>
    by_cases hi : i+1 < l
    · rw [pad_gen h i hi]
      refine Blockwise.gen_mem fun k hk => ?_
      cases k with
      | zero => omega
      | succ k => have := e k (by omega); omega
    · rw [(relations l).small i (by omega),map_one]
      exact Subgroup.one_mem _
  | inv g hg => rw [map_inv]; exact Subgroup.inv_mem _ hg
  | mul g h hg hh => rw [map_mul]; exact Subgroup.mul_mem _ hg hh

end Fixing

section Words
variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] (C : ι → Label k J) (T : Crossing k J)
local notation "P" => pieces C T

/-- The number of leaves before the block with number j. -/
def cut : ∀ m (_ : (P m).index), ℕ → ℕ
  | 0, p, j => if j = 0 then 0 else (show List ι from p).length
  | _+1, _, 0 => 0
  | m+1, i, j+1 => (show List ι from i.1).length + cut m i.2 j

theorem cut_zero (m : ℕ) (i : (P m).index) : cut C T m i 0 = 0 := by
  cases m <;> rfl

theorem cut_last (m : ℕ) (i : (P m).index) : cut C T m i (m+1) = (rows C T m i).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change _ + cut C T m i.2 (m+1) = (_ ++ rows C T m i.2).length
    rw [ih,List.length_append]

/-- The slots of the framed track in terms of the cuts. -/
theorem slot_cut (m : ℕ) (i : (P m).index) (j : ℕ) (h : j ≤ m) :
    (Family.slot C T m i j).1 = cut C T m i j ∧
      cut C T m i j + (Family.slot C T m i j).2 = cut C T m i (j+1) := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨rfl,Nat.zero_add _⟩
  | succ m ih =>
    cases j with
    | zero =>
      refine ⟨rfl,?_⟩
      change 0 + (show List ι from i.1).length = (show List ι from i.1).length + cut C T m i.2 0
      rw [cut_zero C T m i.2]
      exact Nat.add_comm 0 _
    | succ j =>
      obtain ⟨h₁,h₂⟩ := ih i.2 j (by omega)
      refine ⟨congrArg _ h₁,?_⟩
      change _ + cut C T m i.2 j + (Family.slot C T m i.2 j).2 = _ + cut C T m i.2 (j+1)
      rw [← h₂,Nat.add_assoc]

theorem cut_lt (m : ℕ) (i : (P m).index) (hi : alive C T m i) (a b : ℕ) (hab : a < b)
    (hb : b ≤ m+1) : cut C T m i a < cut C T m i b := by
  induction m generalizing a b with
  | zero =>
    obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 1 := by omega
    exact List.length_pos_iff.mpr hi
  | succ m ih =>
    cases b with
    | zero => omega
    | succ b =>
      have pos : 0 < (show List ι from i.1).length := List.length_pos_iff.mpr hi.1
      cases a with
      | zero =>
        change 0 < _ + cut C T m i.2 b
        exact Nat.add_pos_left pos _
      | succ a => exact Nat.add_lt_add_left (ih i.2 hi.2 a b (by omega) (by omega)) _

/-- The cuts between nonempty lists. The last list lies outside the disk. -/
theorem word_cuts {m : ℕ} {i : (P m).index} (hi : alive C T m i) {n : ℕ}
    (hn : (rows C T m i).length = n) : Cuts (cut C T m i) m n :=
  ⟨fun a b hab hb => cut_lt C T m i hi a b hab (by omega),
    by rw [← hn,← cut_last]; exact (cut_lt C T m i hi m (m+1) (by omega) le_rfl).le⟩

/-- §4.2. Independent motions in the disks of the lists keep the cuts. -/
theorem track_blocks (m : ℕ) (i j : (P m).index) (n : ℕ) (g : Disk n)
    (h : DiskTrack C T m i j n g) (hn : (rows C T m i).length = n) :
    (∀ x, cut C T m i x = cut C T m j x) ∧ g ∈ Blockwise (cut C T m i) (m+1) n := by
  induction m generalizing n with
  | zero =>
    have e : shuffle n g (show List ι from i) = (show List ι from j) := h
    have len : (show List ι from i).length = (show List ι from j).length := by
      rw [← e]; exact (shuffle_length g _).symm
    refine ⟨fun x => ?_,?_⟩
    · change (if x = 0 then 0 else _) = if x = 0 then 0 else _
      rw [len]
    · have all : Blockwise (cut C T 0 i) 1 n = ⊤ := by
        rw [eq_top_iff,← closure_gen,Subgroup.closure_le]
        rintro _ ⟨x,rfl⟩
        by_cases hx : x+1 < n
        · refine Blockwise.gen_mem fun k hk => ?_
          have le : cut C T 0 i k = 0 ∨ cut C T 0 i k = n := by
            by_cases hk : k = 0
            · exact Or.inl (ite_eq_left hk)
            · exact Or.inr ((ite_eq_right hk).trans hn)
          omega
        · rw [(relations n).small x (by omega)]
          exact Subgroup.one_mem _
      rw [all]
      trivial
  | succ m ih =>
    obtain ⟨hp,a,b,v,ha,hb,hs,rfl⟩ := h
    obtain ⟨h₁,h₂⟩ := ih i.2 j.2 _ b hb rfl
    have len : (show List ι from i.1).length = (show List ι from j.1).length := by
      rw [← ha]; exact (shuffle_length a _).symm
    refine ⟨fun x => ?_,?_⟩
    · cases x with
      | zero => rfl
      | succ x =>
        change _ + cut C T m i.2 x = _ + cut C T m j.2 x
        rw [h₁,len]
    · refine Subgroup.mul_mem _ ?_ ?_
      · exact Blockwise.up hs h₂ (fun k _ => by
          change _ + cut C T m i.2 k = _
          rw [len]) rfl
      · exact Blockwise.pad hp a rfl fun k _ => Nat.le_add_right _ _

end Words
end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
