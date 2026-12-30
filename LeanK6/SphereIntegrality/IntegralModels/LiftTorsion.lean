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

public import LeanK6.SphereIntegrality.IntegralModels.ApproximateTrace
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology Matrix

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K R α ι : Type*} [NormedField K] [CommRing R] [Algebra K R]
  [Fintype ι] [DecidableEq ι]

namespace Detector
variable (D : Detector K R) (l : Filter α)

theorem cancel_of_ne_zero (d : D.RingAt l) (hd : D.aug l d ≠ 0)
    (z : D.RingAt l) (hz : d * z = 0) : z = 0 := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective (D.cls l) from
    Ideal.Quotient.mkₐ_surjective K _) z
  have e : D.first l x = 0 := by
    have h := congrArg (D.aug l) hz
    rw [map_mul,map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hd
  let u := algebraMap K (D.RingAt l) (D.aug l d)⁻¹
  have hu : D.aug l (u * d) = 1 := by
    rw [map_mul,show D.aug l u = (D.aug l d)⁻¹ from (D.aug l).commutes _,inv_mul_cancel₀ hd]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact ⟨e,D.cancel l hu x (by rw [mul_assoc,hz,mul_zero])⟩

theorem matrix_torsion {S : Type*} [CommRing S] [CharZero K] (φ : S →+* K)
    (reg : ∀ d, φ d ≠ 0 → ∀ z, d * z = 0 → z = 0) {r : ℕ} (hr : 0 < r)
    (U : Matrix ι ι (S)) (h : U ^ r = 1) (e : U.map (φ) = 1) :
    U = 1 := by
  let B := ∑ i ∈ Finset.range r, U^i
  have hf : φ.mapMatrix U = 1 := e
  have hb : φ.mapMatrix B = (r : K) • (1 : Matrix ι ι K) := by
    unfold B
    rw [map_sum]
    simp only [map_pow,hf,one_pow,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  have hd : φ B.det ≠ 0 := by
    rw [φ.map_det B,hb,Matrix.det_smul,det_one,mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne')
  have z : B * (U - 1) = 0 := (geom_sum_mul U r).trans (sub_eq_zero.mpr h)
  have m := congrArg (fun M => B.adjugate * M) z
  rw [← mul_assoc,adjugate_mul,Matrix.smul_mul,one_mul,mul_zero] at m
  apply sub_eq_zero.mp
  ext i j
  exact reg _ hd _ (congrArg (fun M : Matrix ι ι (S) => M i j) m)


theorem torsion [CharZero K] {r : ℕ} (hr : 0 < r)
    (U : Matrix ι ι (D.RingAt l)) (h : U ^ r = 1) (e : U.map (D.aug l) = 1) :
    U = 1 :=
  matrix_torsion (D.aug l).toRingHom (D.cancel_of_ne_zero l) hr U h e

omit [DecidableEq ι] [Fintype ι] in
theorem vanishes (U V : Matrix ι ι (D.bounded l))
    (h : U.map (D.cls l) = V.map (D.cls l)) (j k : ι) :
    Tendsto (fun i => D.v
      (U.map (D.atIndex l i) j k - V.map (D.atIndex l i) j k)) l (𝓝 0) := by
  have e : D.cls l (U j k) = D.cls l (V j k) :=
    congrArg (fun M : Matrix ι ι (D.RingAt l) => M j k) h
  have v : U j k - V j k ∈ D.null l := Ideal.Quotient.eq.mp e
  simpa only [map_sub,Matrix.map_apply] using
    (show Tendsto (fun i => D.v (D.atIndex l i (U j k - V j k))) l (𝓝 0) from v.2)

end Detector

namespace Approximation
variable {Γ G : Type*} [Group Γ] [Group G] {D : Detector K R} {l : Filter α}
    {A : Γ →* Matrix ι ι K} {t : Set Γ} (F : Approximation D l A t)

theorem one_of_rep {g : Γ} (h : F.representation g = 1) (j k : ι) :
    Tendsto (fun i => D.v (F.Y g i j k - (1 : Matrix ι ι R) j k)) l (𝓝 0) := by
  have e : (F.lift g).map (D.cls l) = Matrix.map 1 (D.cls l) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h
  simpa only [lift_index,Matrix.map_one _ (map_zero _) (map_one _)] using
    D.vanishes l _ _ e j k

theorem mul_of_rep {g a b : Γ} (h : F.representation g = F.representation a * F.representation b)
    (j k : ι) :
    Tendsto (fun i => D.v (F.Y g i j k - (F.Y a i * F.Y b i) j k)) l (𝓝 0) := by
  rw [rep_def,rep_def,rep_def,← Matrix.map_mul] at h
  simpa only [lift_index,Matrix.map_mul] using D.vanishes l _ _ h j k

def transport {A' : G →* Matrix ι ι K} {t' : Set G} (s : G → Γ)
    (T : G →* Matrix ι ι (D.RingAt l)) (e : ∀ g, F.representation (s g) = T g)
    (ha : ∀ g, A (s g) = A' g)
    (ht : ∀ g ∈ t', ∃ r : ℕ, 0 < r ∧ A' (g^r) = 1 ∧ T (g^r) = 1) :
    Approximation D l A' t' where
  Y g := F.Y (s g)
  eval g j k := by rw [← ha]; exact F.eval _ j k
  bd g := F.bd _
  one := F.one_of_rep ((e 1).trans (map_one T))
  mul g h := F.mul_of_rep (by rw [e,e,e,map_mul])
  power g hg := by
    obtain ⟨r,hr,hg',ht'⟩ := ht g hg
    exact ⟨r,hr,hg',F.one_of_rep ((e _).trans ht')⟩

end Approximation
end SphereIntegrality
end
