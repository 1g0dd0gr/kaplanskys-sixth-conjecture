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
public import LeanK6.SphereIntegrality.LocalDecompositions.Forward
public import LeanK6.SphereIntegrality.IntegralModels.Continuation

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
open Set HarmonicMaps
namespace Pieces
variable {K W ι : Type} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] [Fintype ι] {n : ℕ}
    {D Q : Pieces K W ι} {s : ι → ℝ} {M N : Bld K W n} {ε a b : ℝ}

def Gap (s : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, s i < s j → s i + ε < s j - ε

def InBand (D : Pieces K W ι) (s : ι → ℝ) (ε a : ℝ) (M N : Bld K W n) : Prop :=
  ∀ i u, u ∈ D.space i → u ≠ 0 →
    |logN N u - logN M u - a*s i| ≤ a*ε

omit [IsUltrametricDist K] in
theorem InBand.flip (e : D.InBand s ε a M N) : D.InBand (-s) ε a N M := by
  intro i u h ne
  rw [Pi.neg_apply,show logN M u - logN N u - a * -s i = -(logN N u - logN M u - a*s i) by ring,abs_neg]
  exact e i u h ne

omit [Fintype ι] in
theorem Gap.neg (g : Gap s ε) : Gap (-s) ε := by
  intro i j h
  simp only [Pi.neg_apply] at h ⊢
  linarith [g j i (by linarith)]

theorem InBand.advance (e : D.InBand s ε a M N) (g : Gap s ε) (p : 0 < a)
    (h : D.Ortho M) (k : D.Ortho N) : Advance s D D M N := by
  refine ⟨.refl _,fun u hu i hi => ?_⟩
  obtain ⟨j,hj⟩ := h.peak hu
  refine ⟨j,hj,?_⟩
  by_contra! lt
  have ni := active_ne hu hi
  have nj := active_ne hu hj
  have l : logN M (D.atIndex j u) = logN M u := congrArg Real.log hj
  have r : logN N (D.atIndex i u) = logN N u := congrArg Real.log hi
  linarith only [l,r,mul_lt_mul_of_pos_left (g i j lt) p,logN_mono M ni (h i _),
    logN_mono N nj (k j _), (abs_le.mp (e i _ (D.mem i _) ni)).2,
    (abs_le.mp (e j _ (D.mem j _) nj)).1]

def Bands (s : ι → ℝ) (ε : ℝ) (F : ℝ → Bld K W n) (x : ℝ) (D : Pieces K W ι) : Prop :=
  ∃ U ∈ 𝓝 x, (∀ y ∈ U, D.Ortho (F y)) ∧
    ∀ u ∈ U, ∀ v ∈ U, u < v → D.InBand s ε (v-u) (F u) (F v)

variable {F : ℝ → Bld K W n} {x : ℝ}

omit [IsUltrametricDist K] in
theorem Bands.ortho (d : Bands s ε F x D) : D.Ortho (F x) := by
  obtain ⟨U,h,o,_⟩ := d
  exact o x (mem_of_mem_nhds h)

theorem Bands.outside (g : Gap s ε) (d : Bands s ε F x D) (q : Bands s ε F x Q)
    {i j : ι} {u : W} (m : u ∈ D.space i) (ne : u ≠ 0) (r : (F x).val (Q.atIndex j u) = (F x).val u) :
    s i = s j := by
  obtain ⟨U,hU,o,d'⟩ := d
  obtain ⟨V,hV,h,q'⟩ := q
  have e : logN (F x) (Q.atIndex j u) = logN (F x) u := congrArg Real.log r
  have nn := active_ne ne r
  have a : x ∈ U := mem_of_mem_nhds hU
  have b : x ∈ V := mem_of_mem_nhds hV
  rcases lt_trichotomy (s i) (s j) with lt|eq|gt
  · have t : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    obtain ⟨y,l,k,p⟩ := (t.and (mem_nhdsWithin_of_mem_nhds (inter_mem hU hV))).exists
    linarith only [e,logN_mono _ nn (h _ p _ u),mul_lt_mul_of_pos_left (g i j lt) (sub_pos.mpr l),
      (abs_le.mp (d' _ a _ k l i u m ne)).2,
      (abs_le.mp (q' _ b _ p l j _ (Q.mem _ _) nn)).1]
  · exact eq
  · have t : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
    obtain ⟨y,l,k,p⟩ := (t.and (mem_nhdsWithin_of_mem_nhds (inter_mem hU hV))).exists
    linarith only [e,logN_mono _ nn (h _ p _ u),mul_lt_mul_of_pos_left (g j i gt) (sub_pos.mpr l),
      (abs_le.mp (d' _ k _ a l i u m ne)).1,
      (abs_le.mp (q' _ p _ b l j _ (Q.mem _ _) nn)).2]

theorem Bands.matches (inj : Function.Injective s) (g : Gap s ε)
    (d : Bands s ε F x D) (q : Bands s ε F x Q) : D.Matches Q (F x) :=
  matches_of_pure d.ortho fun _ j h u m ne =>
    (q.ortho j u).lt_of_ne fun r => h (inj (Bands.outside g d q m ne r))


omit [IsUltrametricDist K] in
theorem Bands.near (d : Bands s ε F x D) :
    ∀ᶠ y in 𝓝 x, Bands s ε F y D ∧
      (x < y → D.InBand s ε (y-x) (F x) (F y)) ∧
      (y < x → D.InBand s ε (x-y) (F y) (F x)) := by
  obtain ⟨U,h,o,r⟩ := d
  have hx := mem_of_mem_nhds h
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy using
    ⟨⟨U,hy,o,r⟩,r x hx y (mem_of_mem_nhds hy),r y (mem_of_mem_nhds hy) x hx⟩

theorem bands_forward (inj : Function.Injective s) (g : Gap s ε) (ab : a ≤ b)
    (P : ℝ → Pieces K W ι) (h : ∀ t ∈ Icc a b, Bands s ε F t (P t)) :
    Advance s (P a) (P b) (F a) (F b) ∧ Advance (-s) (P b) (P a) (F b) (F a) := by
  refine interval_glue ab (fun x y =>
    Advance s (P x) (P y) (F x) (F y) ∧ Advance (-s) (P y) (P x) (F y) (F x))
    (fun _ _ _ _ _ _ _ u v => ⟨u.1.trans v.1,v.2.trans u.2⟩) ?_
  intro x hx
  have d := h x hx
  filter_upwards [self_mem_nhdsWithin, d.near.filter_mono nhdsWithin_le_nhds] with y hy t
  obtain ⟨k,j,l⟩ := t
  have e := k.matches inj g (h y hy)
  have f := e.rev k.ortho
  rcases lt_trichotomy x y with xy|rfl|yx
  · rw [min_eq_right xy.le,max_eq_left xy.le]
    exact ⟨((j xy).advance g (sub_pos.mpr xy) d.ortho k.ortho).trans (e.advance k.ortho _),
      (f.advance (h y hy).ortho _).trans ((j xy).flip.advance g.neg (sub_pos.mpr xy) k.ortho d.ortho)⟩
  · simp only [min_self,max_self]
    exact ⟨.refl _ _ _,.refl _ _ _⟩
  · rw [min_eq_left yx.le,max_eq_right yx.le]
    exact ⟨(f.advance (h y hy).ortho _).trans ((l yx).advance g (sub_pos.mpr yx) k.ortho d.ortho),
      ((l yx).flip.advance g.neg (sub_pos.mpr yx) d.ortho k.ortho).trans (e.advance k.ortho _)⟩

omit [Fintype ι] in
theorem Gap.scale {b : ℝ} (g : Gap s ε) (p : 0 < b) :
    Gap (fun i => b*s i) (b*ε) := by
  intro i j r
  have u := g i j ((mul_lt_mul_iff_right₀ p).mp r)
  linarith [mul_lt_mul_of_pos_left u p]

theorem gap_exists_pos (s : ι → ℝ) : ∃ ε > 0, Gap s ε := by
  have h (i j : ι) : ∀ᶠ d in 𝓝 (0 : ℝ), s i < s j → s i + d < s j - d := by
    by_cases lt : s i < s j
    · have pos : 0 < (s j - s i)/2 := by linarith
      filter_upwards [gt_mem_nhds pos] with x hx _
      change x < _ at hx
      linarith
    exact .of_forall fun _ p => False.elim (lt p)
  have e : ∀ᶠ d in 𝓝 (0 : ℝ), Gap s d :=
    eventually_all.mpr fun i => eventually_all.mpr (h i)
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  exact (pos.and (e.filter_mono nhdsWithin_le_nhds)).exists

end Pieces

end Tilt
end SphereIntegrality
end
