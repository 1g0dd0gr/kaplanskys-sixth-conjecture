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

public import LeanK6.ColoredSpheres.Cabling.Faces
public import LeanK6.ColoredSpheres.Cabling.Pass

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-! §4.2. Motions of the central marks carry the disks rigidly. A braid of
the marks, followed by clutching, is clutching followed by the braid which
moves the disks, and the disks come in the new order of their marks. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo
open Equiv

variable {m r : ℕ}

/-- The mark which carries the strand `k` after the mark `j` is doubled. -/
def undouble (j k : ℕ) : ℕ := if k ≤ j then k else k-1

theorem undouble_place (g : Disk m) (j k : ℕ) :
    undouble ((place m g)⁻¹ j) ((place (m+1) (cable j g))⁻¹ k) = (place m g)⁻¹ (undouble j k) := by
  induction g using disk_induction generalizing j k with
  | one => rw [cable_one,map_one,map_one,inv_one]; rfl
  | atom i =>
    by_cases hi : i+1 < m
    · rw [cable_gen hi,place_gen hi,swap_inv]
      unfold cross
      split_ifs with h₁ h₂ h₃
      · rw [place_gen (by omega),swap_inv]
        simp only [undouble,swap_apply_def]
        split_ifs <;> omega
      · rw [map_mul,place_gen (by omega),place_gen (by omega),mul_inv_rev,swap_inv,swap_inv,
          Perm.mul_apply]
        simp only [undouble,swap_apply_def]
        split_ifs <;> omega
      · rw [map_mul,place_gen (by omega),place_gen (by omega),mul_inv_rev,swap_inv,swap_inv,
          Perm.mul_apply]
        simp only [undouble,swap_apply_def]
        split_ifs <;> omega
      · rw [place_gen (by omega),swap_inv]
        simp only [undouble,swap_apply_def]
        split_ifs <;> omega
    · rw [(relations m).small i (by omega),cable_one,map_one,map_one,inv_one]; rfl
  | mul a b ha hb =>
    rw [cable_mul,map_mul,map_mul,mul_inv_rev,mul_inv_rev,Perm.mul_apply,Perm.mul_apply,
      Perm.mul_apply,hb,ha]
  | inv a ha =>
    have h := ha (place m a j) (place (m+1) (cable (place m a j) a) k)
    rw [show (place m a)⁻¹ (place m a j) = j from (place m a).symm_apply_apply j,
      show (place (m+1) (cable (place m a j) a))⁻¹ (place (m+1) (cable (place m a j) a) k) = k from
        (place (m+1) (cable (place m a j) a)).symm_apply_apply k] at h
    rw [cable_inv,map_inv,map_inv,inv_inv,inv_inv,h]
    exact ((place m a).apply_symm_apply _).symm

theorem place_symm (g : Disk m) (k : Fin m) :
    ((positions m g).symm k).val = (place m g)⁻¹ k.val := by
  symm
  apply Perm.inv_eq_iff_eq.mpr
  rw [place_positions,Equiv.apply_symm_apply]

/-- Doubling a mark after a motion of the marks. -/
theorem double_conj (j : Fin m) (g : Disk m) (x : Motion m) :
    double j (conjMotion g x) =
      conjMotion (cable j.val g) (double ((positions m g).symm j) x) := by
  obtain ⟨b,z⟩ := x
  have hj : ((positions m g).symm j).val = (place m g)⁻¹ j.val := place_symm g j
  apply Prod.ext
  · apply Subtype.ext
    change cable j.val (g * b.val * g⁻¹) *
        ((strandPair j)⁻¹ ^ (z ((positions m g).symm j)).toAdd : ordered (m+1)).val =
      cable j.val g * (cable ((positions m g).symm j).val b.val *
        ((strandPair ((positions m g).symm j))⁻¹ ^ (z ((positions m g).symm j)).toAdd :
          ordered (m+1)).val) * (cable j.val g)⁻¹
    rw [cable_conj _ _ (place_pure b.property),← hj]
    have inner : gen (m+1) j.val ^ 2 =
        cable j.val g * gen (m+1) ((positions m g).symm j).val ^ 2 * (cable j.val g)⁻¹ := by
      have e := cable_inner g j.val
      rw [← hj] at e
      rw [eq_mul_inv_iff_mul_eq,pow_two,pow_two,mul_assoc,← e,← mul_assoc,← e,mul_assoc]
    have turn : ((strandPair j)⁻¹ ^ (z ((positions m g).symm j)).toAdd : ordered (m+1)).val =
        cable j.val g * ((strandPair ((positions m g).symm j))⁻¹ ^
          (z ((positions m g).symm j)).toAdd : ordered (m+1)).val * (cable j.val g)⁻¹ := by
      change (gen (m+1) j.val ^ 2)⁻¹ ^ (z ((positions m g).symm j)).toAdd =
        cable j.val g * (gen (m+1) ((positions m g).symm j).val ^ 2)⁻¹ ^
          (z ((positions m g).symm j)).toAdd * (cable j.val g)⁻¹
      rw [← conj_zpow,inner,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]
    rw [turn]
    group
  · funext k
    change z ((positions m g).symm (merge j k)) =
      z (merge ((positions m g).symm j) ((positions (m+1) (cable j.val g)).symm k))
    refine congrArg z (Fin.ext ?_)
    rw [place_symm]
    change (place m g)⁻¹ (undouble j.val k.val) =
      undouble ((positions m g).symm j).val ((positions (m+1) (cable j.val g)).symm k).val
    rw [hj,place_symm,undouble_place]

theorem place_pad (g : Disk m) (k : ℕ) :
    place (m+1) (pad (Nat.le_succ m) g) k = place m g k := by
  induction g using disk_induction generalizing k with
  | one => rw [map_one,map_one,map_one]
  | atom i =>
    by_cases hi : i+1 < m
    · rw [pad_gen _ i hi,place_gen hi,place_gen (by omega)]
    · rw [(relations m).small i (by omega),map_one,map_one,map_one]
  | inv g h =>
    rw [map_inv,map_inv,map_inv]
    apply Perm.inv_eq_iff_eq.mpr
    rw [h]
    exact ((place m g).apply_symm_apply k).symm
  | mul g h hg hh => rw [map_mul,map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,hh,hg]

theorem pad_conj (g : Disk m) (x : Motion m) :
    adjoinLast m (conjMotion g x) = conjMotion (pad (Nat.le_succ m) g) (adjoinLast m x) := by
  obtain ⟨b,z⟩ := x
  apply Prod.ext
  · apply Subtype.ext
    change pad (Nat.le_succ m) (g * b.val * g⁻¹) = _ * pad (Nat.le_succ m) b.val * _
    rw [map_mul,map_mul,map_inv]
  · funext k
    let k' := (positions (m+1) (pad (Nat.le_succ m) g)).symm k
    have hk : k'.val = (place m g)⁻¹ k.val := by
      change ((positions (m+1) (pad (Nat.le_succ m) g)).symm k).val = _
      rw [place_symm]
      apply Perm.inv_eq_iff_eq.mpr
      rw [place_pad]
      exact ((place m g).apply_symm_apply _).symm
    change (if h : k.val < m then z ((positions m g).symm ⟨k.val,h⟩) else 1) =
      if h : k'.val < m then z ⟨k'.val,h⟩ else 1
    by_cases h : k.val < m
    · have e := place_symm g ⟨k.val,h⟩
      have h' : k'.val < m := by rw [hk,← e]; exact Fin.isLt _
      rw [dite_eq_left h,dite_eq_left h']
      exact congrArg z (Fin.ext (e.trans hk.symm))
    · have h' : ¬k'.val < m := by
        intro h'
        have e := place_positions g ⟨k'.val,h'⟩
        have e' : place m g k'.val = k.val := by
          rw [hk]
          exact (place m g).apply_symm_apply _
        have := (positions m g ⟨k'.val,h'⟩).isLt
        rw [← e] at this
        exact h (e' ▸ this)
      rw [dite_eq_right h,dite_eq_right h']

theorem up_conj (g : Disk m) (x : Motion m) :
    adjoinFirst m (conjMotion g x) = conjMotion (DiskBraids.up m g) (adjoinFirst m x) := by
  obtain ⟨b,z⟩ := x
  apply Prod.ext
  · apply Subtype.ext
    change DiskBraids.up m (g * b.val * g⁻¹) = _ * DiskBraids.up m b.val * _
    rw [map_mul,map_mul,map_inv]
  · funext k
    let k' := (positions (m+1) (DiskBraids.up m g)).symm k
    have hk : k'.val = (place (m+1) (DiskBraids.up m g))⁻¹ k.val := place_symm _ k
    change (if h : 0 < k.val then z ((positions m g).symm ⟨k.val-1,by omega⟩) else 1) =
      if h : 0 < k'.val then z ⟨k'.val-1,by omega⟩ else 1
    by_cases h : 0 < k.val
    · let j : Fin m := ⟨k.val-1,by omega⟩
      have e := place_symm g j
      have h₁ : k'.val = (place m g)⁻¹ j.val + 1 := by
        rw [hk]
        apply Perm.inv_eq_iff_eq.mpr
        rw [(place_up g).2,show place m g ((place m g)⁻¹ j.val) = j.val from
          (place m g).apply_symm_apply _]
        change k.val = k.val-1+1
        omega
      rw [dite_eq_left h,dite_eq_left (by omega)]
      refine congrArg z (Fin.ext ?_)
      change ((positions m g).symm j).val = k'.val-1
      omega
    · have h₀ : k'.val = 0 := by
        rw [hk]
        apply Perm.inv_eq_iff_eq.mpr
        rw [(place_up g).1]
        omega
      rw [dite_eq_right h,dite_eq_right (by omega)]

section Face
theorem face_first (x : Motion m) :
    band r (skip_cuts m 0) (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (adjoinFirst m x) := by
  have q : Twisted.lift ((QuotientGroup.mk' _).comp (adjoinFirst m)) first_power =
      band r (skip_cuts m 0) := by
    apply band_unique
    intro a b hab _
    change QuotientGroup.mk' _ (adjoinFirst m (geoMotion m a b)) = _
    rw [first_geo hab]
    rfl
  rw [← q]
  rfl

theorem face_last (x : Motion m) :
    band r (skip_cuts m (m+1)) (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (adjoinLast m x) := by
  have q : Twisted.lift ((QuotientGroup.mk' _).comp (adjoinLast m)) last_power =
      band r (skip_cuts m (m+1)) := by
    apply band_unique
    intro a b hab hb
    change QuotientGroup.mk' _ (adjoinLast m (geoMotion m a b)) = _
    rw [last_geo hab hb,skip,skip,ite_eq_left (by omega),ite_eq_left (by omega)]
    rfl
  rw [← q]
  rfl

theorem face_double (j : Fin m) (x : Motion m) :
    band r (skip_cuts m (j.val+1)) (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (double j x) := by
  have q : Twisted.lift ((QuotientGroup.mk' _).comp (double j)) (double_power j) =
      band r (skip_cuts m (j.val+1)) := by
    apply band_unique
    intro a b hab hb
    change QuotientGroup.mk' _ (double j (geoMotion m a b)) = _
    have k (x : ℕ) : (if x ≤ j.val then x else x+1) = skip (j.val+1) x := by
      unfold skip
      split_ifs <;> omega
    rw [double_geo j hab hb,k,k]
    rfl
  rw [← q]
  rfl

theorem face_first_conj (g : Disk m) : (band r (skip_cuts m 0)).comp (conjDisk r g) =
    (conjDisk r (DiskBraids.up m g)).comp (band r (skip_cuts m 0)) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,conjDisk_mk,face_first,face_first,conjDisk_mk,up_conj]

theorem face_last_conj (g : Disk m) : (band r (skip_cuts m (m+1))).comp (conjDisk r g) =
    (conjDisk r (pad (Nat.le_succ m) g)).comp (band r (skip_cuts m (m+1))) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,conjDisk_mk,face_last,face_last,conjDisk_mk,pad_conj]

theorem face_double_conj (j : Fin m) (g : Disk m) :
    (band r (skip_cuts m (j.val+1))).comp (conjDisk r g) =
      (conjDisk r (cable j.val g)).comp
        (band r (skip_cuts m (((positions m g).symm j).val+1))) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,conjDisk_mk,face_double,face_double,conjDisk_mk,
    double_conj]
end Face

/-- The disk of `w` marks behind the first `b` marks. -/
theorem inner_conj {w : ℕ} (g : Disk w) : ∀ (d b : ℕ) (hc : Cuts (innerCut b) w (w+d)),
    ∃ g' : Disk (w+d), (band r hc).comp (conjDisk r g) = (conjDisk r g').comp (band r hc) := by
  intro d
  induction d with
  | zero =>
    intro b hc
    exact ⟨g,by rw [band_fixed]; rfl⟩
  | succ d ih =>
    intro b hc
    rcases Nat.eq_zero_or_pos b with rfl|pos
    · have h' : Cuts (innerCut 0) w (w+d) :=
        ⟨fun i j hij _ => by unfold innerCut; omega,by unfold innerCut; omega⟩
      obtain ⟨g',e⟩ := ih 0 h'
      have q : band r hc = (band r (skip_cuts (w+d) (w+d+1))).comp (band r h') := by
        symm
        apply band_unique
        intro x y hxy hy
        rw [MonoidHom.comp_apply,band_geo h' hxy hy,band_geo _ (h'.mono x y hxy hy) (by
          unfold innerCut; omega)]
        unfold skip innerCut
        rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      refine ⟨pad (Nat.le_succ _) g',?_⟩
      rw [q,MonoidHom.comp_assoc,e,← MonoidHom.comp_assoc,face_last_conj,MonoidHom.comp_assoc]
      rfl
    · have hbd : b ≤ d+1 := by have := hc.last; unfold innerCut at this; omega
      have h' : Cuts (innerCut (b-1)) w (w+d) :=
        ⟨fun i j hij _ => by unfold innerCut; omega,by unfold innerCut; omega⟩
      obtain ⟨g',e⟩ := ih (b-1) h'
      have q : band r hc = (band r (skip_cuts (w+d) 0)).comp (band r h') := by
        symm
        apply band_unique
        intro x y hxy hy
        rw [MonoidHom.comp_apply,band_geo h' hxy hy,band_geo _ (h'.mono x y hxy hy) (by
          unfold innerCut; omega)]
        unfold skip innerCut
        rw [ite_eq_right (by omega),ite_eq_right (by omega),show b-1+x+1 = b+x by omega,
          show b-1+y+1 = b+y by omega]
      refine ⟨DiskBraids.up _ g',?_⟩
      rw [q,MonoidHom.comp_assoc,e,← MonoidHom.comp_assoc,face_first_conj,MonoidHom.comp_assoc]
      rfl

/-- The disks fill the large disk. -/
theorem full_conj {t : ℕ} (g : Disk t) : ∀ (d : ℕ) {β : ℕ → ℕ} (hβ : Cuts β t (t+d)),
    β 0 = 0 → β t = t+d → ∃ (g' : Disk (t+d)) (β' : ℕ → ℕ) (hβ' : Cuts β' t (t+d)),
      β' 0 = 0 ∧ β' t = t+d ∧
        (band r hβ).comp (conjDisk r g) = (conjDisk r g').comp (band r hβ') := by
  intro d
  induction d with
  | zero =>
    intro β hβ h₀ h₁
    exact ⟨g,β,hβ,h₀,h₁,by rw [band_fixed]; rfl⟩
  | succ d ih =>
    intro β hβ h₀ h₁
    obtain ⟨s,hs,β₁,k,back⟩ := hβ.exists_skip
    have b₀ := back 0 (by omega)
    have b₁ := back t le_rfl
    have l := k.last
    have s₀ : 0 < s := by
      by_contra e
      unfold skip at b₀
      rw [ite_eq_right (by omega)] at b₀
      omega
    have s₁ : s ≤ t+d := by
      by_contra e
      unfold skip at b₁
      rw [ite_eq_left (by omega)] at b₁
      omega
    have z₀ : β₁ 0 = 0 := by unfold skip at b₀; split_ifs at b₀ <;> omega
    have z₁ : β₁ t = t+d := by unfold skip at b₁; split_ifs at b₁ <;> omega
    obtain ⟨g₁,β₂,k₂,y₀,y₁,e⟩ := ih k z₀ z₁
    obtain ⟨j,rfl⟩ : ∃ j : Fin (t+d), s = j.val+1 := ⟨⟨s-1,by omega⟩,by change s = s-1+1; omega⟩
    let j' := (positions (t+d) g₁).symm j
    have k₃ : Cuts (skip (j'.val+1) ∘ β₂) t (t+(d+1)) := by
      constructor
      · intro a b hab hb
        exact (skip_cuts (t+d) (j'.val+1)).mono _ _ (k₂.mono a b hab hb)
          ((k₂.le hb le_rfl).trans k₂.last)
      · change skip (j'.val+1) (β₂ t) ≤ _
        rw [y₁]
        exact (skip_cuts (t+d) (j'.val+1)).last
    have q : band r hβ = (band r (skip_cuts _ (j.val+1))).comp (band r k) := by
      symm
      apply band_unique
      intro a b hab hb
      rw [MonoidHom.comp_apply,band_geo k hab hb,
        band_geo _ (k.mono a b hab hb) ((k.le hb le_rfl).trans k.last),back a (by omega),back b hb]
    refine ⟨cable j.val g₁,skip (j'.val+1) ∘ β₂,k₃,?_,?_,?_⟩
    · change skip (j'.val+1) (β₂ 0) = 0
      rw [y₀,skip,ite_eq_left (by omega)]
    · change skip (j'.val+1) (β₂ t) = _
      rw [y₁,skip,ite_eq_right (by omega)]
      rfl
    · rw [q,MonoidHom.comp_assoc,e,← MonoidHom.comp_assoc,face_double_conj,MonoidHom.comp_assoc]
      exact congrArg _ (band_comp k₂ (skip_cuts _ _) k₃)

/-- §4.2. A braid of the marks before clutching is a braid of the disks
after clutching with the disks in their new order. The marks outside
all the disks do not move. -/
theorem band_conj {t n : ℕ} {β : ℕ → ℕ} (hβ : Cuts β t n) (g : Disk t) :
    ∃ (g' : Disk n) (β' : ℕ → ℕ) (hβ' : Cuts β' t n), β' 0 = β 0 ∧ β' t = β t ∧
      (band r hβ).comp (conjDisk r g) = (conjDisk r g').comp (band r hβ') := by
  have le (a : ℕ) (ha : a ≤ t) : β 0 ≤ β a := hβ.le (Nat.zero_le a) ha
  have last := hβ.last
  have k : Cuts (fun a => β a-β 0) t (β t-β 0) :=
    ⟨fun a b hab hb => by
      have := hβ.mono a b hab hb
      have := le a (by omega)
      omega,le_rfl⟩
  obtain ⟨d,hd⟩ : ∃ d, β t-β 0 = t+d := ⟨β t-β 0-t,by have := k.size; omega⟩
  obtain ⟨c,hc⟩ : ∃ c, n = t+d+c := ⟨n-(t+d),by omega⟩
  subst hc
  have k' : Cuts (fun a => β a-β 0) t (t+d) := ⟨k.mono,by omega⟩
  obtain ⟨g₁,β₁,k₁,z₀,z₁,e₁⟩ := full_conj (r := r) g d k' (Nat.sub_self _) hd
  have i : Cuts (innerCut (β 0)) (t+d) (t+d+c) :=
    ⟨fun i j hij _ => by unfold innerCut; omega,by have := le t le_rfl; unfold innerCut; omega⟩
  obtain ⟨g₂,e₂⟩ := inner_conj (r := r) g₁ c (β 0) i
  have k₂ : Cuts (innerCut (β 0) ∘ β₁) t (t+d+c) :=
    ⟨fun a b hab hb => by
      have := k₁.mono a b hab hb
      change β 0+β₁ a < β 0+β₁ b
      omega,by
      have := le t le_rfl
      change β 0+β₁ t ≤ _
      omega⟩
  have q : band r hβ = (band r i).comp (band r k') := by
    symm
    apply band_unique
    intro a b hab hb
    rw [MonoidHom.comp_apply,band_geo k' hab hb,
      band_geo i (k'.mono a b hab hb) ((k'.le hb le_rfl).trans k'.last)]
    have := le a (by omega)
    have := le b hb
    unfold innerCut
    rw [show β 0+(β a-β 0) = β a by omega,show β 0+(β b-β 0) = β b by omega]
  refine ⟨g₂,innerCut (β 0) ∘ β₁,k₂,?_,?_,?_⟩
  · change β 0+β₁ 0 = β 0
    omega
  · have := le t le_rfl
    change β 0+β₁ t = β t
    omega
  · rw [q,MonoidHom.comp_assoc,e₁,← MonoidHom.comp_assoc,e₂,MonoidHom.comp_assoc]
    exact congrArg _ (band_comp k₁ i k₂)

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
