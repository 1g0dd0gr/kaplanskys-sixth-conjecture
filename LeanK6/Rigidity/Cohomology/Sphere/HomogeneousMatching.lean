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

public import LeanK6.Rigidity.Cohomology.Sphere.HomogeneousCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false

variable {m : ℕ}

/-- Change homogeneous representatives independently, and apply one common
linear transformation. The determinant tracks the tangent density. -/
def Equivalent (x y : HomFrames m) : Prop :=
  ∃ (M : Fractional), M.det ≠ 0 ∧ ∃ s : Fin m → ℂˣ,
    (∀ i, V y i = (s i).val • M.linear (V x i)) ∧
    ∀ i, density y i = (s i).val^2 * M.det * density x i

theorem Equivalent.refl (x : HomFrames m) : Equivalent x x := by
  refine ⟨Fractional.identity,by simp [Fractional.identity,Fractional.det],fun _ => 1,?_,?_⟩
  · intro i
    simp [Fractional.linear_identity]
  · simp [Fractional.identity,Fractional.det]

theorem Equivalent.symm {x y : HomFrames m} (h : Equivalent x y) : Equivalent y x := by
  obtain ⟨M,hM,s,hv,hd⟩ := h
  refine ⟨M.matrixInv,by rw [M.det_inv hM]; exact inv_ne_zero hM,fun i => (s i)⁻¹,?_,?_⟩
  · intro i
    rw [hv,M.matrixInv.linear_smul,M.linear_inv hM,smul_smul]
    simp only [Units.val_inv_eq_inv_val]
    rw [inv_mul_cancel₀ (s i).ne_zero,one_smul]
  · intro i
    rw [hd,M.det_inv hM]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [hM,(s i).ne_zero] <;> ring

theorem Equivalent.trans {x y z : HomFrames m} (h : Equivalent x y) (k : Equivalent y z) :
    Equivalent x z := by
  obtain ⟨M,hM,s,hm,hm'⟩ := h
  obtain ⟨N,hN,t,hn,hn'⟩ := k
  refine ⟨N.matrixComp M,by rw [Fractional.det_comp]; exact mul_ne_zero hN hM,
    fun i => t i*s i,?_,?_⟩
  · intro i
    rw [hn,hm,N.linear_smul,smul_smul,Fractional.linear_comp]
    rfl
  · intro i
    rw [hn',hm',Fractional.det_comp]
    change _ = ((t i).val*(s i).val)^2 * (N.det*M.det) * density x i
    ring

def homogeneousSetoid (m : ℕ) : Setoid (HomFrames m) where
  r := Equivalent
  iseqv := ⟨Equivalent.refl,Equivalent.symm,Equivalent.trans⟩

abbrev Homogeneous (m : ℕ) := Quotient (homogeneousSetoid m)

theorem HomAct_equivalent (M : Fractional) (h : M.det ≠ 0) (v : HomFrames m) :
    Equivalent v (HomAct M h v) := by
  refine ⟨M,h,fun _ => 1,?_,?_⟩
  · simp [V_act]
  · simp [density_act]

def ofAffine (x : Ordered m) : HomFrames m :=
  (homify (x,fun _ => oneFrame)).val

theorem V_ofAffine (x : Ordered m) (i : Fin m) :
    V (ofAffine x) i = (x.1.val i,1) := by
  change (x.1.val i * 1,1) = _
  rw [mul_one]

theorem density_ofAffine (x : Ordered m) (i : Fin m) :
    density (ofAffine x) i = -(x.2 i).val := by
  change -(x.2 i).val * 1^2 = _
  rw [one_pow,mul_one]

theorem homify_equivalent (w : Ordered m × Frames m) :
    Equivalent (ofAffine w.1) (homify w).val := by
  refine ⟨Fractional.identity,by simp [Fractional.identity,Fractional.det],
    fun i => Units.mk0 (w.2 i).val (w.2 i).property,?_,?_⟩
  · intro i
    rw [Fractional.linear_identity,V_ofAffine]
    apply Prod.ext
    · change w.1.1.val i * (w.2 i).val = (w.2 i).val * w.1.1.val i
      exact mul_comm _ _
    · change (w.2 i).val = (w.2 i).val * 1
      rw [mul_one]
  · intro i
    rw [density_ofAffine]
    change -(w.1.2 i).val * (w.2 i).val^2 =
      (w.2 i).val^2 * (1*1-0*0) * -(w.1.2 i).val
    ring

theorem read_equivalent (M : Fractional) (h : M.det ≠ 0) (v : HomDomain (m:=m) M) :
    Equivalent v.val (ofAffine (read M h v)) := by
  have k := homify_equivalent (readHomeo M h v)
  change Equivalent (ofAffine (read M h v))
    (homify (dehom (⟨HomAct M h v.val,v.property⟩ : HomOpen m))).val at k
  rw [homify_dehom] at k
  exact (HomAct_equivalent M h v.val).trans k.symm

variable {n : ℕ}

theorem ofAffine_match {x y : Ordered (n+3)} :
    Equivalent (ofAffine x) (ofAffine y) ↔ ∃ M, AffineMatch M x y := by
  constructor
  · rintro ⟨M,hM,s,hv,hd⟩
    have e (i : Fin (n+3)) : (1:ℂ) = (s i).val * M.den (x.1.val i) := by
      have w := congrArg Prod.snd (hv i)
      rw [V_ofAffine,V_ofAffine] at w
      change (1:ℂ) = (s i).val * (M.c*x.1.val i+M.d*1) at w
      simpa [Fractional.den] using! w
    have ne (i : Fin (n+3)) : M.den (x.1.val i) ≠ 0 := fun z =>
      one_ne_zero ((e i).trans (by rw [z,mul_zero]))
    have coeff (i : Fin (n+3)) : (s i).val = (M.den (x.1.val i))⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff (ne i)).mpr
      exact (e i).symm
    refine ⟨M,hM,ne,?_,?_⟩
    · intro i
      have k := congrArg Prod.fst (hv i)
      rw [V_ofAffine,V_ofAffine] at k
      change y.1.val i = (s i).val * (M.a*x.1.val i+M.b*1) at k
      rw [coeff i,mul_one,mul_comm,←div_eq_mul_inv] at k
      exact k
    · intro i
      have k := hd i
      rw [density_ofAffine,density_ofAffine,coeff,inv_pow] at k
      apply neg_injective
      rw [k,Fractional.slope]
      ring
  · rintro ⟨M,hM,hden,hp,ht⟩
    let s (i : Fin (n+3)) : ℂˣ := Units.mk0 (M.den (x.1.val i))⁻¹ (inv_ne_zero (hden i))
    refine ⟨M,hM,s,?_,?_⟩
    · intro i
      rw [V_ofAffine,V_ofAffine,hp]
      apply Prod.ext
      · change (M.a*x.1.val i+M.b)/(M.den (x.1.val i)) =
          (M.den (x.1.val i))⁻¹ * (M.a*x.1.val i+M.b*1)
        rw [mul_one,div_eq_mul_inv,mul_comm]
      · change (1:ℂ) = (M.den (x.1.val i))⁻¹ * (M.c*x.1.val i+M.d*1)
        rw [mul_one,←Fractional.den,inv_mul_cancel₀ (hden i)]
    · intro i
      rw [density_ofAffine,density_ofAffine,ht]
      change -(M.slope (x.1.val i) * (x.2 i).val) =
        (M.den (x.1.val i))⁻¹^2 * M.det * -(x.2 i).val
      rw [Fractional.slope,inv_pow,div_eq_mul_inv]
      ring

theorem hom_norm_iff {x y : Ordered (n+3)} :
    norm x = norm y ↔ Equivalent (ofAffine x) (ofAffine y) :=
  norm_eq_iff.trans ofAffine_match.symm

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
