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
public import LeanK6.SphereIntegrality.LocalDecompositions.Orthogonal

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
open Module Finset DirectSum HarmonicMaps

namespace Pieces
variable {K W ι κ : Type} [NormedField K] [IsUltrametricDist K] [AddCommGroup W]
  [Module K W] [Fintype ι] [Fintype κ] {n : ℕ} {D : Pieces K W ι}
  {N M L : Bld K W n} {p q : ι → ℝ}

theorem ortho_of_frame [DecidableEq ι] {k : ι → ℕ}
    (β : ∀ i, Basis (Fin (k i)) K (D.space i)) (h : Along D.internal k N) :
    D.Ortho N := by
  intro i u
  let v := fun j => (⟨D.atIndex j u,D.mem j u⟩ : D.space j)
  have b := (along_iff D.internal β N).mp h v i
  change N.val _ ≤ N.val (∑ j, D.atIndex j u) at b
  rwa [D.total] at b

theorem Ortho.frame (h : D.Ortho N) :
    ∃ (b : Basis (Fin n) K W) (a : Fin n → ℝ) (f : Fin n → ι),
      N = Bld.pt b a ∧ (∀ j, b j ∈ D.space (f j)) ∧
      ∀ r : ι → ℝ, let N' := Bld.pt b (fun j => a j + r (f j))
                   D.Ortho N' ∧ D.Shifts N N' r := by
  classical
  obtain ⟨b₀,_,_⟩ := N.2
  let _ := b₀.finiteDimensional_of_finite
  let k := fun i => finrank K (D.space i)
  let β : ∀ i, Basis (Fin (k i)) K (D.space i) := fun _ => finBasis _ _
  obtain ⟨y,w,e⟩ := h.along β
  let b := D.internal.collectedBasis y
  let σ := b.indexEquiv b₀
  have eq (q : (Σ i, Fin (k i)) → ℝ) : wnorm (b.reindex σ) (q ∘ σ.symm) = wnorm b q := by
    funext u
    simp only [wnorm,Basis.repr_reindex_apply,Function.comp_apply]
    exact σ.symm.iSup_comp (g := fun i => ‖b.repr u i‖ * Real.exp (q i))
  refine ⟨b.reindex σ,w ∘ σ.symm,fun j => (σ.symm j).1,Subtype.ext (e.trans (eq w).symm),?_,?_⟩
  · intro j
    rw [Basis.reindex_apply]
    exact D.internal.collectedBasis_mem y _
  intro r
  let w' := fun i : Σ i, Fin (k i) => w i + r i.1
  let M := Bld.pt (b.reindex σ) (w' ∘ σ.symm)
  have m : M.val = wnorm (D.internal.collectedBasis y) w' := eq _
  refine ⟨ortho_of_frame (N := M) β ⟨y,w',m⟩,?_⟩
  intro i u hu
  change M.val u = _
  rw [m,e,coll_restrict D.internal y w' i ⟨u,hu⟩,coll_restrict D.internal y w i ⟨u,hu⟩]
  simp only [wnorm,w',Real.exp_add]
  rw [Real.mul_iSup_of_nonneg (Real.exp_pos _).le]
  congr 1; funext j; ring

theorem Shifts.log (h : D.Shifts N M p) {i : ι} {u : W} (hu : u ∈ D.space i)
    (e : u ≠ 0) : logN M u = logN N u + p i := by
  rw [logN,logN,h i u hu,Real.log_mul (Real.exp_pos _).ne' (mag_pos _ e).ne',
    Real.log_exp,add_comm]

theorem shifts_of_log (h : ∀ i u, u ∈ D.space i → u ≠ 0 → logN M u = logN N u + p i) :
    D.Shifts N M p := by
  intro i u hu
  by_cases e : u = 0
  · rw [e,mag_zero,mag_zero,mul_zero]
  have k := congrArg Real.exp (h i u hu e)
  rwa [logN,logN,Real.exp_log (mag_pos _ e),Real.exp_add,
    Real.exp_log (mag_pos _ e),mul_comm] at k

theorem Shifts.unique (hm : D.Shifts N M p) (hl : D.Shifts N L p)
    (om : D.Ortho M) (ol : D.Ortho L) : M = L :=
  ol.eq_of_pieces om fun i u hu => (hm i u hu).trans (hl i u hu).symm

omit [IsUltrametricDist K] in
theorem Shifts.trans (hm : D.Shifts N M p) (hl : D.Shifts M L q) : D.Shifts N L (p+q) := by
  intro i u hu
  rw [hl i u hu,hm i u hu,Pi.add_apply,Real.exp_add]
  ring

omit [IsUltrametricDist K] in
theorem Shifts.diff (hm : D.Shifts N M p) (hl : D.Shifts N L q) : D.Shifts M L (q-p) := by
  intro i u hu
  rw [hl i u hu,hm i u hu,Pi.sub_apply,Real.exp_sub]
  field_simp

theorem Ortho.exists_shift (h : D.Ortho N) (p : ι → ℝ) :
    ∃ M, D.Ortho M ∧ D.Shifts N M p := by
  obtain ⟨_,_,_,_,_,e⟩ := h.frame
  exact ⟨_,e p⟩

def rescale (D : Pieces K W ι) (N : Bld K W n) (p : ι → ℝ) : Bld K W n :=
  open Classical in if e : D.Ortho N then (e.exists_shift p).choose else N

theorem Ortho.rescaled (h : D.Ortho N) (p : ι → ℝ) :
    D.Ortho (D.rescale N p) ∧ D.Shifts N (D.rescale N p) p := by
  rw [rescale,dite_eq_left h]
  exact (h.exists_shift p).choose_spec

theorem Ortho.rescale_zero (h : D.Ortho N) : D.rescale N 0 = N := by
  obtain ⟨g,s⟩ := h.rescaled 0
  exact h.eq_of_pieces g (fun i u hu => by simpa using s i u hu)

end Pieces

end Tilt
end SphereIntegrality
end
