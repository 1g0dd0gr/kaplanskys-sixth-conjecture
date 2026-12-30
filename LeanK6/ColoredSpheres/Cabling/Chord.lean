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

public import LeanK6.ColoredSpheres.Cabling.Component
public import LeanK6.ColoredSpheres.Cabling.Remove

@[expose] public section

set_option autoImplicit false

/-! §4.5. The chords between the marks of a sphere and the turns of the
marks. The distinguished mark is the outside of the disk. A chord between
two marks on the same side of a node comes from the corresponding
component. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Canonical

variable {r : ℕ}

/-- A chord in terms of the twists about consecutive marks. -/
theorem chord_geo {m l t : ℕ} (h : l+t+1 < m) :
    (QuotientGroup.mk' _ ((⟨Chords.chord m l t,Chords.chord_mem _ _ _⟩,1) : Motion m) :
      Twisted m r) =
      geo r m (l+1) (l+t+1) * (geo r m l (l+t+1))⁻¹ * geo r m l (l+t+2) *
        (geo r m (l+1) (l+t+2))⁻¹ := by
  simp only [geo,← map_inv,← map_mul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change Chords.chord m l t = twist m (l+1) (l+t+1-(l+1)) * (twist m l (l+t+1-l))⁻¹ *
      twist m l (l+t+2-l) * (twist m (l+1) (l+t+2-(l+1)))⁻¹
    rw [show l+t+1-(l+1) = t by omega,show l+t+1-l = t+1 by omega,
      show l+t+2-l = t+1+1 by omega,show l+t+2-(l+1) = t+1 by omega,chord_split h,
      around_split,around_split]
    group
  · funext k
    change (1 : Multiplicative ℤ) = span m (l+1) (l+t+1) k * (span m l (l+t+1) k)⁻¹ *
      span m l (l+t+2) k * (span m (l+1) (l+t+2) k)⁻¹
    unfold span
    split_ifs <;> first | rfl | omega

section Range
variable {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (hs : 1 ≤ s)

theorem outer_mem (x : Twisted t r) : outerHom r e ha hs x ∈ (clutchHom r e ha hs).range :=
  ⟨(x,1),DFunLike.congr_fun (clutch_inl e ha hs) x⟩

theorem inner_mem (x : Twisted s r) : innerHom r e ha x ∈ (clutchHom r e ha hs).range :=
  ⟨(1,x),DFunLike.congr_fun (clutch_inr e ha hs) x⟩

/-- A disk which does not cross the glued disk. -/
theorem clutch_range {x y : ℕ} (hxy : x < y) (hy : y ≤ n)
    (h : ((x ≤ a ∨ a+s ≤ x) ∧ (y ≤ a ∨ a+s ≤ y)) ∨ (a ≤ x ∧ y ≤ a+s)) :
    geo r n x y ∈ (clutchHom r e ha hs).range := by
  rcases h with ⟨hx,hy'⟩|⟨hx,hy'⟩
  · have back (z : ℕ) (hz : z ≤ a ∨ a+s ≤ z) :
        outerCut a s (if z ≤ a then z else z-(s-1)) = z := by
      unfold outerCut
      split_ifs <;> omega
    have lt : (if x ≤ a then x else x-(s-1)) < (if y ≤ a then y else y-(s-1)) := by
      split_ifs <;> omega
    have le : (if y ≤ a then y else y-(s-1)) ≤ t := by
      split_ifs <;> omega
    have q := outer_geo (r := r) e ha hs lt le
    rw [back x hx,back y hy'] at q
    rw [← q]
    exact outer_mem e ha hs _
  · have q := inner_geo (r := r) e ha (show x-a < y-a by omega) (show y-a ≤ s by omega)
    rw [show a+(x-a) = x by omega,show a+(y-a) = y by omega] at q
    rw [← q]
    exact inner_mem e ha hs _

theorem clutch_chord {l t' : ℕ} (hl : l+t'+1 < n)
    (h : (a ≤ l ∧ l < a+s) ↔ (a ≤ l+t'+1 ∧ l+t'+1 < a+s)) :
    (QuotientGroup.mk' _ ((⟨Chords.chord n l t',Chords.chord_mem _ _ _⟩,1) : Motion n) :
      Twisted n r) ∈ (clutchHom r e ha hs).range := by
  rw [chord_geo hl]
  have first : geo r n (l+1) (l+t'+1) ∈ (clutchHom r e ha hs).range := by
    rcases Nat.eq_zero_or_pos t' with rfl|ht
    · have q : geo r n (l+1) (l+0+1) = 1 := by
        refine (congrArg (QuotientGroup.mk' _) (Prod.ext (Subtype.ext ?_) ?_)).trans (map_one _)
        · change twist n (l+1) (l+0+1-(l+1)) = 1
          rw [show l+0+1-(l+1) = 0 by omega]
          rfl
        · funext k
          change span n (l+1) (l+0+1) k = 1
          unfold span
          rw [ite_eq_right (by omega)]
      rw [q]
      exact Subgroup.one_mem _
    · exact clutch_range e ha hs (by omega) (by omega) (by omega)
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ first ?_) ?_) ?_
  · exact Subgroup.inv_mem _ (clutch_range e ha hs (by omega) (by omega) (by omega))
  · exact clutch_range e ha hs (by omega) (by omega) (by omega)
  · exact Subgroup.inv_mem _ (clutch_range e ha hs (by omega) (by omega) (by omega))

end Range

section Motions
variable (r) (m : ℕ)

/-- The turns of all the marks of the sphere; the turn of the outer mark
is the inverse of the twist about the whole disk. -/
def markFrames : Torus.Wind (Fin (m+1)) →* Twisted m r where
  toFun z := (geo r m 0 m)⁻¹ ^ (z 0).toAdd *
    QuotientGroup.mk' _ ((1,fun k => z k.succ) : Motion m)
  map_one' := by
    change (geo r m 0 m)⁻¹ ^ (0 : ℤ) * QuotientGroup.mk' _ (1 : Motion m) = 1
    rw [zpow_zero,map_one,one_mul]
  map_mul' u v := by
    change (geo r m 0 m)⁻¹ ^ ((u 0).toAdd+(v 0).toAdd) *
        QuotientGroup.mk' _ (((1,fun k => u k.succ) : Motion m) * (1,fun k => v k.succ)) = _
    rw [map_mul,zpow_add]
    have c : Commute ((geo r m 0 m)⁻¹ ^ (v 0).toAdd)
        (QuotientGroup.mk' _ ((1,fun k => u k.succ) : Motion m)) :=
      (wind_commute _ _).symm
    rw [mul_assoc,mul_assoc,← mul_assoc _ (QuotientGroup.mk' _ _) (QuotientGroup.mk' _ _),
      c.eq,mul_assoc]

variable {r m} {J : Type} [Group J] (π : Twisted m r →* J)

/-- The motions of the marks of the sphere, one of them outside the disk. -/
def sphereMotions (onto : Function.Surjective π) : Detection.Motions (m+1) J where
  disk := (π.comp ((QuotientGroup.mk' _).comp (MonoidHom.inl _ _))).comp (forgetFirst m)
  wind := π.comp (markFrames r m)
  factor := by
    intro g
    obtain ⟨x,rfl⟩ := onto g
    obtain ⟨⟨b,z⟩,rfl⟩ := QuotientGroup.mk'_surjective _ x
    refine ⟨upPure m b,Fin.cons 1 z,?_⟩
    change _ = π (QuotientGroup.mk' _ ((forgetFirst m (upPure m b),1) : Motion m)) *
      π ((geo r m 0 m)⁻¹ ^ (0 : ℤ) * QuotientGroup.mk' _ ((1,z) : Motion m))
    rw [forget_up,zpow_zero,one_mul,← map_mul,← split]

/-- A chord between two marks on the same side of the node and the turn
of any mark come from the component. -/
theorem chord_keeps (onto : Function.Surjective π) {t s a₀ : ℕ} (e : t+s = m+1) (ha : a₀ < t)
    (hs : 1 ≤ s) (a b : Fin (m+1))
    (side : (a₀ < a.val ∧ a.val ≤ a₀+s) ↔ (a₀ < b.val ∧ b.val ≤ a₀+s)) :
    ∃ w, (sphereMotions π onto).chord a b = π (clutchHom r e ha hs w) := by
  suffices ∃ g ∈ (clutchHom r e ha hs).range, (sphereMotions π onto).chord a b = π g by
    obtain ⟨_,⟨w,rfl⟩,h⟩ := this
    exact ⟨w,h⟩
  by_cases hab : a = b
  · subst b
    refine ⟨markFrames r m (Torus.axis a),?_,?_⟩
    · rcases Fin.eq_zero_or_eq_succ a with rfl|⟨k,rfl⟩
      · have q : markFrames r m (Torus.axis 0) = (geo r m 0 m)⁻¹ := by
          change (geo r m 0 m)⁻¹ ^ ((Torus.axis (0 : Fin (m+1))) 0).toAdd *
            QuotientGroup.mk' _ ((1,fun k => Torus.axis (0 : Fin (m+1)) k.succ) : Motion m) = _
          have h₁ : (Torus.axis (0 : Fin (m+1)) 0).toAdd = 1 := by
            rw [Torus.axis,Pi.mulSingle_eq_same]; rfl
          have h₂ : (fun k : Fin m => Torus.axis (0 : Fin (m+1)) k.succ) = 1 := by
            funext k
            rw [Torus.axis,Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero k)]; rfl
          rw [h₁,h₂,zpow_one]
          change _ * QuotientGroup.mk' _ (1 : Motion m) = _
          rw [map_one,mul_one]
        rw [q]
        refine Subgroup.inv_mem _ ?_
        rcases Nat.eq_zero_or_pos m with rfl|hm
        · have z : geo r 0 0 0 = 1 := by
            refine (congrArg (QuotientGroup.mk' _) (Prod.ext (Subtype.ext rfl) ?_)).trans (map_one _)
            funext k
            exact k.elim0
          rw [z]
          exact Subgroup.one_mem _
        · exact clutch_range e ha hs hm le_rfl (by omega)
      · have q : markFrames r m (Torus.axis k.succ) = (geo r m k.val (k.val+1))⁻¹ := by
          change (geo r m 0 m)⁻¹ ^ ((Torus.axis k.succ) (0 : Fin (m+1))).toAdd *
            QuotientGroup.mk' _ ((1,fun j => Torus.axis k.succ j.succ) : Motion m) = _
          have h₁ : (Torus.axis k.succ (0 : Fin (m+1))).toAdd = 0 := by
            rw [Torus.axis,Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero k).symm]; rfl
          rw [h₁,zpow_zero,one_mul,geo_single,← map_inv]
          refine congrArg (QuotientGroup.mk' _) (Prod.ext rfl ?_)
          funext j
          change Torus.axis k.succ j.succ = (span m k.val (k.val+1) j)⁻¹
          unfold span
          by_cases h : j = k
          · subst j
            rw [Torus.axis,Pi.mulSingle_eq_same,ite_eq_left ⟨le_rfl,Nat.lt_succ_self _⟩]
            rfl
          · have h' : j.val ≠ k.val := fun h' => h (Fin.ext h')
            rw [Torus.axis,Pi.mulSingle_eq_of_ne (fun h' => h (Fin.succ_injective _ h')),
              ite_eq_right (by omega)]
            rfl
        rw [q]
        refine Subgroup.inv_mem _ (clutch_range e ha hs (Nat.lt_succ_self _) k.isLt (by omega))
    · rw [Detection.Motions.chord,ite_eq_left rfl]
      rfl
  · by_cases lt : a < b
    · have lt' : a.val < b.val := lt
      have form : (sphereMotions π onto).chord a b =
          π (QuotientGroup.mk' _ ((forgetFirst m ⟨Chords.chord (m+1) a.val (b.val-a.val-1),
            Chords.chord_mem _ _ _⟩,1) : Motion m)) := by
        rw [Detection.Motions.chord,ite_eq_right hab,ite_eq_left lt]
        rfl
      rcases Fin.eq_zero_or_eq_succ a with rfl|⟨l,rfl⟩
      · refine ⟨1,Subgroup.one_mem _,?_⟩
        rw [form]
        have q : forgetFirst m ⟨Chords.chord (m+1) (0 : Fin (m+1)).val
            (b.val-(0 : Fin (m+1)).val-1),Chords.chord_mem _ _ _⟩ = 1 :=
          Subtype.ext (forget_chord_zero _ (by
            change b.val-0-1+1 ≤ m
            change 0 < b.val at lt'
            omega))
        rw [q]
        exact congrArg π (map_one _)
      · have hl : l.succ.val = l.val+1 := rfl
        have q : forgetFirst m ⟨Chords.chord (m+1) l.succ.val (b.val-l.succ.val-1),
            Chords.chord_mem _ _ _⟩ =
            ⟨Chords.chord m l.val (b.val-l.val-2),Chords.chord_mem _ _ _⟩ := by
          apply Subtype.ext
          change without 0 (Chords.chord (m+1) (l.val+1) (b.val-(l.val+1)-1)) = _
          rw [show b.val-(l.val+1)-1 = b.val-l.val-2 by omega,forget_chord_succ]
        rw [q] at form
        refine ⟨_,clutch_chord e ha hs (by omega) ?_,form⟩
        have b₁ := b.isLt
        rw [hl] at side
        constructor
        · intro h
          have := side.mp (by omega)
          omega
        · intro h
          have := side.mpr (by omega)
          omega
    · refine ⟨1,Subgroup.one_mem _,?_⟩
      rw [Detection.Motions.chord,ite_eq_right hab,ite_eq_right lt,map_one]

end Motions

end LeanK6.PeriodMaps.Harmonic
end
