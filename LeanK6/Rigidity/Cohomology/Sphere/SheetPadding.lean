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

public import LeanK6.Rigidity.Cohomology.Sphere.SheetRepresentative
public import LeanK6.ColoredSpheres.RibbonOperators.Pad

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

open LeanK6.ColoredSpheres.Braid DiskBraids Atlas

namespace Bare
variable {m n : ℕ} {g h : Perm m} {g' h' : Perm n} {e : m ≤ n}

structure Band (e : m ≤ n) (a : Route g) (b : Route g') : Prop where
  keep : ∀ t i, strand b t (Fin.castLE e i) = strand a t i
  fixed : ∀ t i, m ≤ i.val → strand b t i = (origin n).val i

namespace Band
variable {a : Route g} {b : Route g'} {c : Route h} {d : Route h'}

theorem keep_perm (H : Band e a b) (i : Fin m) :
    g' (Fin.castLE e i) = Fin.castLE e (g i) := by
  have k := H.keep 1 i
  rw [strand,strand,b.target,a.target] at k
  exact (origin n).property k

theorem fixed_perm (H : Band e a b) (i : Fin n) (hi : m ≤ i.val) : g' i = i := by
  have k := H.fixed 1 i hi
  rw [strand,b.target] at k
  exact (origin n).property k

theorem product (H : Band e a b) (J : Band e c d) :
    Band e (thenRoute a c) (thenRoute b d) := by
  constructor
  · intro t i
    rw [strand,strand,thenRoute,thenRoute,Path.trans_apply,Path.trans_apply]
    split
    · exact J.keep _ i
    · change strand b _ (h' (Fin.castLE e i)) = strand a _ (h i)
      rw [J.keep_perm,H.keep]
  intro t i hi
  rw [strand,thenRoute,Path.trans_apply]
  split
  · exact J.fixed _ i hi
  · change strand b _ (h' i) = _
    rw [J.fixed_perm i hi,H.fixed _ _ hi]

theorem inverse (H : Band e a b) : Band e (reverse a) (reverse b) := by
  constructor
  · intro t i
    have hi : g'⁻¹ (Fin.castLE e i) = Fin.castLE e (g⁻¹ i) :=
      g'.symm_apply_eq.mpr (by rw [H.keep_perm,permutation_apply_inv])
    change strand b (unitInterval.symm t) (g'⁻¹ (Fin.castLE e i)) =
      strand a (unitInterval.symm t) (g⁻¹ i)
    rw [hi,H.keep]
  intro t i hi
  have he : g'⁻¹ i = i := g'.symm_apply_eq.mpr (H.fixed_perm i hi).symm
  change strand b (unitInterval.symm t) (g'⁻¹ i) = _
  rw [he,H.fixed _ _ hi]

theorem constant (e : m ≤ n) : Band (g := (1 : Perm m)) (g' := (1 : Perm n)) e
    (Path.refl (origin m)) (Path.refl (origin n)) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem turn_band (e : m ≤ n) (u : Edge m) (v : Edge n) (huv : u.i = v.i) :
    Band e (turn u.s) (turn v.s) := by
  have hl : v.l = Fin.castLE e u.l := Fin.ext huv.symm
  have hr : v.r = Fin.castLE e u.r := Fin.ext (congrArg Nat.succ huv.symm)
  constructor
  · intro t i
    have he : v.s (Fin.castLE e i) = Fin.castLE e (u.s i) := by
      rw [Edge.s,Edge.s,hl,hr,Equiv.swap_apply_def,Equiv.swap_apply_def]
      simp only [Fin.ext_iff,Fin.val_castLE]
      split_ifs <;> rfl
    rw [turn_strand,turn_strand,he]
    rfl
  intro t i hi
  have hl' : i ≠ v.l := by
    rw [hl]
    intro h
    exact (not_lt.mpr hi) (by rw [h]; exact u.l.isLt)
  have hr' : i ≠ v.r := by
    rw [hr]
    intro h
    exact (not_lt.mpr hi) (by rw [h]; exact u.r.isLt)
  rw [turn_strand,v.fixed hl' hr',blend_self]
  rfl

end Band

def Paired (e : m ≤ n) (x : Disk m) : Prop :=
  ∃ (g : Perm m) (g' : Perm n) (a : Route g) (b : Route g'),
    artin a = x ∧ artin b = pad e x ∧ Bounded a ∧ Band e a b

theorem paired_one (e : m ≤ n) : Paired e 1 := by
  refine ⟨1,1,Path.refl _,Path.refl _,artin_const _,?_,bounded_const _,Band.constant _⟩
  rw [map_one]
  exact artin_const _

theorem paired (e : m ≤ n) (x : Disk m) : Paired e x := by
  induction x using disk_induction with
  | one => exact paired_one _
  | atom i =>
    by_cases hi : i+1 < m
    · let u : Edge m := ⟨i,hi⟩
      let v : Edge n := ⟨i,hi.trans_le e⟩
      exact ⟨u.s,v.s,turn u.s,turn v.s,artin_edge u,
        (artin_edge v).trans (pad_gen e i hi).symm,bounded_turn _,Band.turn_band e u v rfl⟩
    rw [(relations m).small i (le_of_not_gt hi)]
    exact paired_one _
  | inv x hx =>
    obtain ⟨g,g',a,b,ha,hb,h,H⟩ := hx
    exact ⟨_,_,reverse a,reverse b,(artin_inverse _).trans (congrArg Inv.inv ha),
      (artin_inverse _).trans ((congrArg Inv.inv hb).trans (map_inv _ _).symm),
      h.inverse,H.inverse⟩
  | mul x y hx hy =>
    obtain ⟨g,g',a,b,ha,hb,h,H⟩ := hx
    obtain ⟨j,j',c,d,hc,hd,k,J⟩ := hy
    exact ⟨_,_,thenRoute a c,thenRoute b d,(artin_product a c).trans (congrArg₂ (· * ·) ha hc),
      (artin_product b d).trans ((congrArg₂ (· * ·) hb hd).trans (map_mul _ _ _).symm),
      h.product k,H.product J⟩

end Bare

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
