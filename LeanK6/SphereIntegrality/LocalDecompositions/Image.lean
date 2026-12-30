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
public import LeanK6.SphereIntegrality.NormDeformations.LocalPlane
public import LeanK6.SphereIntegrality.HarmonicMaps.Carry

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

theorem push_val (L : W ≃ₗ[K] W) (N : Bld K W n) (u : W) :
    (Bld.act L N).val (L u) = N.val u := congrArg N.val (L.symm_apply_apply u)

theorem push_log (L : W ≃ₗ[K] W) (N : Bld K W n) (u : W) :
    logN (Bld.act L N) (L u) = logN N u := congrArg Real.log (push_val L N u)

theorem push_comp (L J : W ≃ₗ[K] W) (N : Bld K W n) :
    Bld.act (L.trans J) N = Bld.act J (Bld.act L N) := rfl

theorem push_inv (L : W ≃ₗ[K] W) (N : Bld K W n) :
    Bld.act L.symm (Bld.act L N) = N :=
  Subtype.ext (funext fun u => push_val L N u)

theorem push_iso (L : W ≃ₗ[K] W) (h : ∀ u, N.val (L u) = N.val u) :
    Bld.act L N = N := by
  apply Subtype.ext
  funext u
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [push_val,h]

theorem NearNorm.push {X : Type} {l : Filter X} {F : X → Bld K W n}
    (h : NearNorm F l N) (L : W ≃ₗ[K] W) :
    NearNorm (fun x => Bld.act L (F x)) l (Bld.act L N) := by
  intro ε he
  filter_upwards [h ε he] with x hx u hu
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [push_log,push_log]
  exact hx v (by intro e; rw [e,map_zero] at hu; contradiction)

namespace Pieces

theorem Ortho.push (h : D.Ortho N) (L : W ≃ₗ[K] W) :
    (D.move L).Ortho (Bld.act L N) := by
  intro i u
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [move_apply,push_val,push_val]
  exact h i _

theorem Shifts.push {p : ι → ℝ} (h : D.Shifts N M p) (L : W ≃ₗ[K] W) :
    (D.move L).Shifts (Bld.act L N) (Bld.act L M) p := by
  intro i u hu
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [push_val,push_val]
  exact h i v ((D.move_mem L i v).mp hu)

theorem InBand.push {s : ι → ℝ} {ε a : ℝ} (h : D.InBand s ε a N M) (L : W ≃ₗ[K] W) :
    (D.move L).InBand s ε a (Bld.act L N) (Bld.act L M) := by
  intro i u hu ne
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [push_log,push_log]
  exact h i v ((D.move_mem L i v).mp hu) (by intro e; rw [e,map_zero] at ne; contradiction)

theorem Ortho.push_rescale (h : D.Ortho N) (L : W ≃ₗ[K] W) (p : ι → ℝ) :
    Bld.act L (D.rescale N p) = (D.move L).rescale (Bld.act L N) p := by
  obtain ⟨k,r⟩ := h.rescaled p
  obtain ⟨j,t⟩ := (h.push L).rescaled p
  exact (r.push L).unique t (k.push L) j

omit [IsUltrametricDist K] in
theorem move_join (L : W ≃ₗ[K] W) (eq : ∀ u, L u = D.joinMap Q u) : D.move L = Q := by
  have e : (D.move L).atIndex = Q.atIndex := by
    funext i
    apply LinearMap.ext
    intro u
    obtain ⟨v,rfl⟩ := L.surjective u
    rw [move_apply,eq,eq,join_proj]
  have ext (U V : Pieces K W ι) (e : U.atIndex = V.atIndex) : U = V := by
    cases U; cases V; congr
  exact ext _ _ e

theorem Matches.push_rescale (e : D.Matches Q N) (h : D.Ortho N)
    (L : W ≃ₗ[K] W) (eq : ∀ u, L u = D.joinMap Q u) (p : ι → ℝ) :
    Bld.act L (D.rescale N p) = Q.rescale N p := by
  rw [h.push_rescale,move_join L eq,push_iso L (fun u => by rw [eq,e.iso])]

theorem Ortho.rescale_group {κ : Type} [Fintype κ] [DecidableEq κ]
    (h : D.Ortho N) (f : ι → κ) (p : κ → ℝ) :
    D.rescale N (p ∘ f) = (D.group f).rescale N p := by
  obtain ⟨k,r⟩ := h.rescaled (p ∘ f)
  obtain ⟨j,t⟩ := (h.group f).rescaled p
  exact (Shifts.group h k f p r).unique t (k.group _) j

end Pieces

theorem NearNorm.rescale {X : Type} {l : Filter X} {F : X → Bld K W n}
    {p : X → ι → ℝ} {q : ι → ℝ} (h : NearNorm F l N) (g : D.Ortho N)
    (o : ∀ᶠ x in l, D.Ortho (F x)) (e : ∀ i, Tendsto (fun x => p x i) l (𝓝 (q i))) :
    NearNorm (fun x => D.rescale (F x) (p x)) l (D.rescale N q) := by
  intro ε he
  have m (i : ι) : ∀ᶠ x in l, |p x i - q i| < ε/2 := by
    simpa only [Real.dist_eq] using (e i).eventually (ball_mem_nhds _ (half_pos he) :
      ∀ᶠ z in 𝓝 (q i), dist z (q i) < ε / 2)
  filter_upwards [h _ (half_pos he),o,eventually_all.mpr m] with x hx ox mx
  obtain ⟨a,b⟩ := g.rescaled q
  obtain ⟨c,d⟩ := ox.rescaled (p x)
  apply a.log_abs c
  intro i u hu ne
  rw [d.log hu ne,b.log hu ne,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (hx u ne) (mx i).le).trans_eq (add_halves ε))

end Tilt
end SphereIntegrality
end
