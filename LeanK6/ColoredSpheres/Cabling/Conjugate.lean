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

public import LeanK6.ColoredSpheres.Cabling.Band
public import LeanK6.ColoredSpheres.Cabling.Pole

@[expose] public section

set_option autoImplicit false

/-! §4.1. Relabelling. A braid which moves the marks acts on the group of
ordered motions by conjugation, and moves the frames with their marks. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps.Sphere.Geo

variable {m r : ℕ}

/-- The frames after the motion c of their marks. -/
def moveFrames (c : Disk m) : Torus.Wind (Fin m) →* Torus.Wind (Fin m) where
  toFun z k := z ((positions m c).symm k)
  map_one' := rfl
  map_mul' _ _ := rfl

def conjPure (c : Disk m) : ordered m →* ordered m where
  toFun b := ⟨c * b.val * c⁻¹,orderedNormal.conj_mem _ b.property _⟩
  map_one' := Subtype.ext (by change c * 1 * c⁻¹ = 1; rw [mul_one,mul_inv_cancel])
  map_mul' a b := Subtype.ext (by
    change c * (a.val*b.val) * c⁻¹ = c * a.val * c⁻¹ * (c * b.val * c⁻¹)
    group)

def conjMotion (c : Disk m) : Motion m →* Motion m := (conjPure c).prodMap (moveFrames c)

theorem move_axis (c : Disk m) (i : Fin m) :
    moveFrames c (Torus.axis i) = Torus.axis (positions m c i) := by
  funext k
  change Torus.axis i ((positions m c).symm k) = Torus.axis (positions m c i) k
  by_cases h : k = positions m c i
  · subst k
    rw [Equiv.symm_apply_apply,Torus.axis,Torus.axis,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  · rw [Torus.axis,Torus.axis,Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne]
    intro e
    exact h (by rw [← e,Equiv.apply_symm_apply])

theorem conj_turning (c : Disk m) {x : Motion m} (h : x ∈ turning m) :
    conjMotion c x ∈ turning m := by
  rcases h with ⟨b,⟨g,l,t,hl,e⟩,rfl⟩|⟨i,rfl⟩
  · refine Or.inl ⟨conjPure c b,⟨c*g,l,t,hl,?_⟩,Prod.ext rfl (map_one (moveFrames c))⟩
    change c * b.val * c⁻¹ = _
    rw [e]; group
  · exact Or.inr ⟨positions m c i,Prod.ext (map_one (conjPure c)) (move_axis c i)⟩

variable (r) in
/-- The action of a relabelling on the group of the disk. -/
def conjDisk (c : Disk m) : Twisted m r →* Twisted m r :=
  Twisted.lift ((QuotientGroup.mk' _).comp (conjMotion c)) fun x hx => by
    rw [MonoidHom.comp_apply,← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (OrderedPowers.relation _ r (conj_turning c hx))

theorem conjDisk_mk (c : Disk m) (x : Motion m) :
    conjDisk r c (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (conjMotion c x) := rfl

theorem conjDisk_one : conjDisk r (1 : Disk m) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [conjDisk_mk]
  refine congrArg _ (Prod.ext (Subtype.ext ?_) ?_)
  · change 1 * x.1.val * 1⁻¹ = x.1.val
    rw [one_mul,inv_one,mul_one]
  · funext k
    change x.2 ((positions m 1).symm k) = x.2 k
    rw [map_one]; rfl

theorem conjDisk_mul (c d : Disk m) : conjDisk r (c*d) = (conjDisk r c).comp (conjDisk r d) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [MonoidHom.comp_apply,conjDisk_mk,conjDisk_mk,conjDisk_mk]
  refine congrArg _ (Prod.ext (Subtype.ext ?_) ?_)
  · change c*d * x.1.val * (c*d)⁻¹ = c * (d * x.1.val * d⁻¹) * c⁻¹
    group
  · funext k
    change x.2 ((positions m (c*d)).symm k) = x.2 ((positions m d).symm ((positions m c).symm k))
    rw [map_mul]; rfl

theorem conjDisk_inv_left (c : Disk m) : (conjDisk r c⁻¹).comp (conjDisk r c) = MonoidHom.id _ := by
  rw [← conjDisk_mul,inv_mul_cancel,conjDisk_one]

theorem conjDisk_inv_right (c : Disk m) : (conjDisk r c).comp (conjDisk r c⁻¹) = MonoidHom.id _ := by
  rw [← conjDisk_mul,mul_inv_cancel,conjDisk_one]

theorem conjDisk_onto (c : Disk m) : Function.Surjective (conjDisk r c) := fun x =>
  ⟨conjDisk r c⁻¹ x,DFunLike.congr_fun (conjDisk_inv_right c) x⟩

/-- An ordered motion acts by an inner automorphism. -/
theorem conjDisk_pure (b : ordered m) (x : Twisted m r) :
    conjDisk r b.val x = QuotientGroup.mk' _ ((b,1) : Motion m) * x *
      (QuotientGroup.mk' _ ((b,1) : Motion m))⁻¹ := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [conjDisk_mk,← map_inv,← map_mul,← map_mul]
  refine congrArg _ (Prod.ext rfl ?_)
  funext k
  change x.2 ((positions m b.val).symm k) = 1 * x.2 k * 1⁻¹
  rw [ordered_positions b.property,one_mul,inv_one,mul_one]
  rfl

/-- A crossing within a disk or outside it does not move its twist. -/
theorem conj_gen_geo {i a b : ℕ} (h : a ≤ b) (hb : b ≤ m)
    (hi : (a ≤ i ∧ i+1 < b) ∨ i+1 < a ∨ b ≤ i) :
    conjDisk r (gen m i) (geo r m a b) = geo r m a b := by
  by_cases hm : i+1 < m
  swap
  · rw [(relations m).small i (by omega),conjDisk_one]; rfl
  rw [geo,conjDisk_mk]
  refine congrArg _ (Prod.ext (Subtype.ext ?_) ?_)
  · change gen m i * twist m a (b-a) * (gen m i)⁻¹ = twist m a (b-a)
    have c : Commute (twist m a (b-a)) (gen m i) := by
      rcases hi with hi|hi
      · exact commute_twist_gen (by omega) hi.1 (by omega)
      · refine (commute_twist fun j hj hj' => ?_).symm
        rcases hi with hi|hi
        · exact (relations m).far i j (by omega)
        · exact ((relations m).far j i (by omega)).symm
    rw [← c.eq,mul_inv_cancel_right]
  · funext k
    let e : Edge m := ⟨i,hm⟩
    change span m a b ((positions m (gen m i)).symm k) = span m a b k
    rw [show positions m (gen m i) = e.s from edge_project e,Edge.s,Equiv.symm_swap,
      Equiv.swap_apply_def]
    have l : e.l.val = i := rfl
    have r : e.r.val = i+1 := rfl
    unfold span
    split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ <;> first
      | rfl
      | (exfalso; simp only [Fin.ext_iff] at *; omega)

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
