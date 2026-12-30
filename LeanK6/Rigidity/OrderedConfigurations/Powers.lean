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

public import LeanK6.Rigidity.OrderedConfigurations.Projection

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

theorem reduced_geo {a b : ℕ} (h : a < b) (hb : b ≤ m) :
    reduced m (geoMotion (m+1) a b) = geoMotion m a b := by
  have tail : (span (m+1) a b (Fin.last m)).toAdd = 0 := by
    erw [span,ite_eq_right (by simp only [Fin.val_last]; omega)]
    rfl
  apply Prod.ext
  · change omitLast m ⟨twist (m+1) a (b-a),_⟩ *
      middle m ^ (-(span (m+1) a b (Fin.last m)).toAdd) = _
    rw [tail,neg_zero,zpow_zero,mul_one]
    exact Subtype.ext (carry_initial (by omega))
  · funext i
    apply Multiplicative.toAdd.injective
    change (span (m+1) a b i.castSucc).toAdd + (span (m+1) a b (Fin.last m)).toAdd +
      2 * (windings (m+1) (twist (m+1) a (b-a))).left.toAdd i.castSucc (Fin.last m) =
        (span m a b i).toAdd
    rw [tail,add_zero,wind_twist (by omega),block,Fin.val_last,
      ite_eq_right (by omega),mul_zero,add_zero]
    rfl

def rotateFree (r m : ℕ) : ordered m →* Twisted m r :=
  (QuotientGroup.mk' _).comp (MonoidHom.inl _ _)

theorem middle_power (r m : ℕ) : rotateFree r m (middle m) ^ r = 1 :=
  round_power (middle_round m)

theorem omit_power {x : ordered (m+1)} (h : x ∈ round (m+1)) :
    rotateFree r m (omitLast m x) ^ r = 1 := by
  obtain ⟨y,hy,e|e⟩ := omit_round x h
  · rw [e]
    exact round_power hy
  · rw [e,map_mul,(center y).inv_left.symm.map (rotateFree r m) |>.mul_pow,
      map_inv,inv_pow,middle_power,inv_one,mul_one]
    exact round_power hy

theorem reduced_power (r : ℕ) (x : Motion (m+1)) (hx : x ∈ turning (m+1)) :
    (QuotientGroup.mk' _ (reduced m x) : Twisted m r) ^ r = 1 := by
  let z : Motion m →* Twisted m r := QuotientGroup.mk' _
  have fst : rotateFree r m (reduced m x).1 ^ r = 1 := by
    rcases hx with ⟨b,h,rfl⟩|⟨i,rfl⟩
    · change rotateFree r m (omitLast m b * middle m ^ (-(0:ℤ))) ^ r = _
      rw [neg_zero,zpow_zero,mul_one]
      exact omit_power h
    · let w := -(Latitude.Torus.axis i (Fin.last m)).toAdd
      change rotateFree r m (omitLast m 1 * middle m ^ w) ^ r = _
      rw [map_one,one_mul,map_zpow,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,
        middle_power,one_zpow]
  let a : Motion m := ((reduced m x).1,1)
  let b : Motion m := (1,(reduced m x).2)
  have c : Commute a b := Prod.commute_iff.mpr ⟨Commute.one_right _,Commute.one_left _⟩
  have e : reduced m x = a*b := Prod.ext (mul_one _).symm (one_mul _).symm
  change z _ ^ r = 1
  rw [e,map_mul,(c.map z).mul_pow,show z a ^ r = 1 from fst,one_mul]
  exact wind_power _

def project (r m : ℕ) : Twisted (m+1) r →* Twisted m r :=
  Twisted.lift ((QuotientGroup.mk' _).comp (reduced m)) (reduced_power r)

theorem project_mk (x : Motion (m+1)) :
    project r m (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ (reduced m x) := rfl

theorem project_geo {a b : ℕ} (h : a < b) (hb : b ≤ m) :
    project r m (geo r (m+1) a b) = geo r m a b :=
  congrArg (QuotientGroup.mk' _) (reduced_geo h hb)

end LeanK6.Divisibility.Ordered
end

