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
public import LeanK6.SphereIntegrality.WeightProfiles.BranchAction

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
variable {K W X : Type} [TopologicalSpace X] [NormedField K] [IsUltrametricDist K]
    [AddCommGroup W] [Module K W] {n : ℕ}

theorem Model.similar_of_refines {M T : Model X K W n} {x : X} (L : W ≃ₗ[K] W)
    (a : ∀ᶠ y in 𝓝 x, Bld.act L (M.N y) = T.N y)
    (o : ∀ᶠ y in 𝓝 x, M.D.Ortho (M.N y)) (g : T.Regular x)
    (f : M.ι → T.ι) (e : (M.D.move L).Refines T.D (T.N x) f)
    (r : ∀ᶠ y in 𝓝 x, ∀ i, M.w i y = T.w (f i) y) : M.Similar T x := by
  classical
  have b : (M.D.move L).Ortho (T.N x) := by
    rw [← a.self_of_nhds]; exact o.self_of_nhds.push L
  have h := e.matches b g.ortho
  apply Model.Similar.symm
  refine ⟨L.trans h.equiv,?_⟩
  filter_upwards [a,o,r,h.near g.1] with y ay oy ry hy t
  have q : (M.D.move L).Ortho (T.N y) := by rw [← ay]; exact oy.push L
  have s : (fun i => ⟪t,M.w i y⟫) = (fun j => ⟪t,T.w j y⟫) ∘ f :=
    funext fun i => congrArg (fun z => ⟪t,z⟫) (ry i)
  simp only [Model.rep,Model.val]
  rw [push_comp,oy.push_rescale L,ay,s,q.rescale_group]
  exact (hy.push_rescale (q.group f) h.equiv (fun _ => rfl) _).symm

omit [IsUltrametricDist K] in
theorem Pieces.refines_refl_move {ι : Type} [Fintype ι] {D : Pieces K W ι} {N : Bld K W n} {κ : Type} [Fintype κ] {B : Pieces K W κ} {f : κ → ι}
    (h : B.Refines D N f) : (B.move (LinearEquiv.refl K W)).Refines D N f := by
  intro k i e u m ne
  exact h k i e u ((B.move_mem (LinearEquiv.refl _ _) k u).mp m) ne

end Tilt
end SphereIntegrality
end
