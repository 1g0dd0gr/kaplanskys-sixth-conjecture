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
public import LeanK6.SphereIntegrality.NormDeformations.BlockLog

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
open Module HarmonicMaps Finset Metric
open scoped ContDiff
variable {K W E : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {F : E → Bld K W n} {x : E}

namespace Pieces
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {D : Pieces K W ι}
    {α : ι → Covec E} {β : κ → Covec E} {ε : ℝ} {U : Set E}

theorem Approx.group (h : D.Approx F α U ε) (f : ι → κ)
    (eq : ∀ i v, v ∈ D.space i → v ≠ 0 → α i = β (f i)) :
    (D.group f).Approx F β U ε := by
  refine ⟨fun y hy => (h.ortho _ hy).group f,?_⟩
  intro y hy z hz i v m p
  have q (w : E) : (F w).val ((D.group f).atIndex i v) = (F w).val v :=
    congrArg _ ((D.group _).fixed m)
  have up (a b : E) (ha : a ∈ U) (hb : b ∈ U) :
      logN (F a) v - logN (F b) v - β i (a-b) ≤ ε * ‖a-b‖ := by
    obtain ⟨j,e,l⟩ := group_peak (h.ortho _ ha) f p (q a)
    have ne := active_ne p l
    have g := (abs_le.mp (h.est a ha b hb j _ (D.mem _ _) ne)).2
    rw [eq j _ (D.mem _ _) ne,e] at g
    have r : logN (F a) (D.atIndex j v) = logN (F a) v := congrArg Real.log l
    linarith only [r,g,logN_mono _ ne (h.ortho _ hb j v)]
  have r := up z y hz hy
  rw [norm_sub_rev,← neg_sub y z,map_neg] at r
  exact abs_le.mpr ⟨by linarith,up y z hy hz⟩

theorem Strict.group (h : D.Strict F x α) (f : ι → κ)
    (eq : ∀ i v, v ∈ D.space i → v ≠ 0 → α i = β (f i)) :
    (D.group f).Strict F x β := by
  intro ε e
  obtain ⟨U,u,b⟩ := h _ e
  exact ⟨U,u,b.group f eq⟩

end Pieces

namespace Block
variable (f : Form F x) {d : Sheets E} {g : f.ι → Fin d.k}

def coarse (g : f.ι → Fin d.k) : Pieces K W (Fin d.k) :=
  (Pieces.ofInternal f.hV).group g

theorem mass (i : f.ι) : (Pieces.ofInternal f.hV).mass i = f.κ i := by
  rw [Pieces.mass,Pieces.ofInternal_space,finrank_eq_card_basis (f.β i),Fintype.card_fin]

theorem coarse_strict (a : d.Of f g) :
    (coarse f (d := d) g).Strict F x (fun i => d.wt i x) := by
  refine (strict f).group g fun i v m ne => a.same i ?_
  have b : Nontrivial ((Pieces.ofInternal f.hV).space i) :=
    ⟨⟨⟨v,m⟩,0,fun h => ne (congrArg Subtype.val h)⟩⟩
  rw [Pieces.ofInternal_space] at b
  rw [← Fintype.card_fin (f.κ i),← finrank_eq_card_basis (f.β i)]
  let _ := (f.β i).finiteDimensional_of_finite
  exact (finrank_pos_iff_of_free K _).mpr b |>.ne'

theorem coarse_mass [CharZero K] (a : d.Of f g) (i : Fin d.k) :
    (coarse f (d := d) g).mass i = d.m i := by
  obtain ⟨b,_⟩ := (F x).2
  let _ := b.finiteDimensional_of_finite
  rw [coarse,Pieces.mass_group,a.mult]
  exact sum_congr rfl (fun j _ => mass f j)

theorem exists_decomposition [CharZero K] (p : 0 < n) (f : Form F x) :
    ∃ (k : ℕ) (D : Pieces K W (Fin k)) (α : Fin k → Covec E), 0 < k ∧ k ≤ n ∧
      Function.Injective α ∧ D.Full ∧ D.Strict F x α := by
  obtain ⟨d,g,h⟩ := f.exists_sheets p
  let D := coarse f (d := d) g
  obtain ⟨b,_⟩ := (F x).2
  let _ := b.finiteDimensional_of_finite
  have m : D.Full := Pieces.full_of_pos fun i => (coarse_mass f h i).symm ▸ h.pos i
  have w : finrank K W = n := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  have k := m.card
  rw [Fintype.card_fin,w] at k
  refine ⟨_,D,_,?_,k,h.inj,m,coarse_strict f h⟩
  have z := D.mass_total
  rw [w] at z
  by_contra! no
  have : IsEmpty (Fin d.k) := ⟨fun i => (Nat.not_lt_zero _) (i.isLt.trans_le no)⟩
  exact p.ne (by simpa using z)

end Block

end Tilt
end SphereIntegrality
end
