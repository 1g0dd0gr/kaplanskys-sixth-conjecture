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
public import LeanK6.SphereIntegrality.LocalDecompositions.Image

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open scoped RealInnerProductSpace
open Set HarmonicMaps Metric
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q : Pieces K W ι} {N M : Bld K W n}

namespace Pieces
variable {s : ι → ℝ} {A B : Bld K W n} {ε a b : ℝ}

theorem test_matches (inj : Function.Injective s) (g : Gap s ε)
    (ha : 0 < a) (hb : 0 < b) (d : D.Ortho M) (q : Q.Ortho M)
    (qa : Q.Ortho A) (qb : Q.Ortho B) (d₁ : D.InBand s ε a A M)
    (d₂ : D.InBand s ε b M B) (q₁ : Q.InBand s ε a A M) (q₂ : Q.InBand s ε b M B) :
    D.Matches Q M := by
  apply matches_of_pure d
  intro i j h u m ne
  refine (q j u).lt_of_ne fun r => h (inj ?_)
  have e : logN M (Q.atIndex j u) = logN M u := congrArg Real.log r
  have nn := active_ne ne r
  rcases lt_trichotomy (s i) (s j) with lt|eq|gt
  · linarith only [e,logN_mono _ nn (qb j u),mul_lt_mul_of_pos_left (g i j lt) hb,
      (abs_le.mp (d₂ i u m ne)).2,(abs_le.mp (q₂ j _ (Q.mem _ _) nn)).1]
  · exact eq
  · linarith only [e,logN_mono _ nn (qa j u),mul_lt_mul_of_pos_left (g j i gt) ha,
      (abs_le.mp (d₁ i u m ne)).1,(abs_le.mp (q₁ j _ (Q.mem _ _) nn)).2]

omit [IsUltrametricDist K] in
theorem Advance.order {t : ι → ℝ} (h : Advance s D Q M N)
    (k : ∀ i j, s i ≤ s j → t i ≤ t j) : Advance t D Q M N := by
  refine ⟨h.equiv,fun u ne i hi => ?_⟩
  obtain ⟨j,hj,e⟩ := h.step u ne i hi
  exact ⟨j,hj,k j i e⟩

end Pieces

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set E} {s : ι → ℝ} {ε : ℝ} {a b : E}

def Aims (V : Set E) (x y : E) : Prop := ∃ t : ℝ, 0 < t ∧ ∃ d ∈ V, y-x = t • d

theorem Aims.open_pair (h : Aims V a b) (o : IsOpen V) :
    ∀ᶠ x in 𝓝 (a,b), Aims V x.1 x.2 := by
  obtain ⟨t,p,d,m,e⟩ := h
  have c : Continuous (fun x : E × E => t⁻¹ • (x.2 - x.1)) := by fun_prop
  have law : t⁻¹ • (b-a) ∈ V := by rw [e,inv_smul_smul₀ p.ne']; exact m
  filter_upwards [(c.tendsto (a,b)).eventually (o.mem_nhds law)] with x hx
  exact ⟨t,p,_,hx,(smul_inv_smul₀ p.ne' _).symm⟩

open Pieces
def AlongSector (F : E → Bld K W n) (P : E → Pieces K W ι) (s : ι → ℝ)
    (ε : ℝ) (V : Set E) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, (∀ y ∈ U, (P x).Ortho (F y)) ∧
    ∀ y ∈ U, ∀ z ∈ U, ∀ t : ℝ, 0 < t → ∀ d ∈ V, z-y = t • d →
      (P x).InBand s ε t (F y) (F z)

variable {F : E → Bld K W n} {P : E → Pieces K W ι} {U : Set E}

omit [IsUltrametricDist K] in
theorem AlongSector.ortho (h : AlongSector F P s ε V a) : (P a).Ortho (F a) := by
  obtain ⟨_,hu,o,_⟩ := h
  exact o _ (mem_of_mem_nhds hu)

theorem AlongSector.advance (inj : Function.Injective s) (g : Gap s ε)
    (hu : Convex ℝ U) (reg : ∀ x ∈ U, AlongSector F P s ε V x)
    (ha : a ∈ U) (hb : b ∈ U) (e : Aims V a b) :
    Advance s (P a) (P b) (F a) (F b) ∧ Advance (-s) (P b) (P a) (F b) (F a) := by
  obtain ⟨t,p,d,m,ab⟩ := e
  let l := AffineMap.lineMap (k := ℝ) a b
  have cl : Continuous l := continuous_const.lineMap continuous_const continuous_id
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      Bands (fun i => t*s i) (t*ε) (F ∘ l) r (P (l r)) := by
    obtain ⟨Z,hz,o,y⟩ := reg _ (hu.lineMap_mem ha hb hr)
    refine ⟨_,(cl.tendsto r).eventually hz,fun u w => o (l u) w,fun u w v k lt => ?_⟩
    have eq : l v - l u = ((v-u)*t) • d := by
      simp only [l,AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub,ab,← sub_smul,smul_smul,sub_mul]
    intro i f hf ne
    simpa only [Function.comp_apply,mul_assoc] using
      y (l u) w (l v) k _ (mul_pos (sub_pos.mpr lt) p) d m eq i f hf ne
  have it : Function.Injective (fun i => t*s i) := fun _ _ e => inj (mul_left_cancel₀ p.ne' e)
  obtain ⟨f,b'⟩ := bands_forward it (g.scale p) zero_le_one (P ∘ l) h
  simp only [Function.comp_apply,l,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] at f b'
  exact ⟨f.order fun _ _ e => (mul_le_mul_iff_right₀ p).mp e,
    b'.order fun _ _ e => neg_le_neg ((mul_le_mul_iff_right₀ p).mp (neg_le_neg_iff.mp e))⟩


theorem AlongSector.fixed (inj : Function.Injective s) (g : Gap s ε)
    (hu : Convex ℝ U) (reg : ∀ x ∈ U, AlongSector F P s ε V x)
    (ha : a ∈ U) (hb : b ∈ U) (o : IsOpen V) {z : E}
    (u : z ∈ closure U) (l : Aims V a z) (r : Aims V z b) :
    ∃ B : Pieces K W ι, ∀ᶠ x in 𝓝 z, x ∈ U → B.Matches (P x) (F x) := by
  have near : ∀ᶠ x in 𝓝 z, Aims V a x ∧ Aims V x b :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (l.open_pair o)).and
      ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (r.open_pair o))
  obtain ⟨x,⟨ax,xb⟩,hx⟩ := mem_closure_iff_nhds.mp u _ near
  obtain ⟨B,h⟩ := fixed_decomposition inj (reg x hx).ortho
    (advance inj g hu reg ha hx ax).1 (advance inj g hu reg hx hb xb).2
  refine ⟨B,?_⟩
  filter_upwards [near] with y hy ky
  exact (h _ _ (reg y ky).ortho (advance inj g hu reg ha ky hy.1).1
    (advance inj g hu reg ky hb hy.2).2).2

end Tilt
end SphereIntegrality
end
