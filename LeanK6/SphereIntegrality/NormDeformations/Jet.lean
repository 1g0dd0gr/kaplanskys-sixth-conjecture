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
public import LeanK6.SphereIntegrality.LocalDecompositions.Differentials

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
open Set HarmonicMaps Metric Pieces
namespace Model
variable {K W E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedField K] [IsUltrametricDist K] [AddCommGroup W] [Module K W] {n : ℕ}
    {M : Model E K W n} {x : E} {v : ℂ} {F : E × ℂ → Bld K W n} {L J : W ≃ₗ[K] W}

structure Jet (M : Model E K W n) (x : E) (P : ℝ) where
  α : M.ι → Covec E
  g : M.ι → Covec E
  r : M.ι → E → ℝ
  strict : M.D.Strict M.N x α
  deriv : ∀ i, HasStrictFDerivAt (r i) (g i) x
  lift : ∀ᶠ y in 𝓝 x, ∀ i, M.w i y = phase P (r i y)

namespace Jet
variable {P : ℝ} (H : M.Jet x P)

include H in
theorem lifted : M.Lifted x P := by
  exact ⟨H.r,fun i => (H.deriv i).hasFDerivAt.differentiableAt,H.lift⟩

include H in
theorem regular : M.Regular x := by
  refine ⟨H.strict.near,H.strict.ortho,fun i => ?_⟩
  exact ((phase_cont P).continuousAt.comp (H.deriv i).hasFDerivAt.continuousAt).congr
    (H.lift.mono (fun _ h => (h i).symm))

def slope (v : ℂ) (i : M.ι) := tilted P v (H.r i x) (H.α i) (H.g i)

theorem strict_tilted (v : ℂ) : M.D.Strict M.val (x,v) (H.slope v) := by
  intro ε e
  obtain ⟨U,u,b⟩ := H.strict _ (half_pos e)
  let L := fun (i : M.ι) (p : E × ℂ) => ⟪p.2,phase P (H.r i p.1)⟫
  let T := fun i => phaseDifferential P v (H.r i x) (H.g i)
  have h (i : M.ι) : ∀ᶠ z in 𝓝 ((x,v),(x,v)),
      ‖L i z.1 - L i z.2 - T i (z.1-z.2)‖ ≤ ε/2 * ‖z.1-z.2‖ :=
    strict_estimate (phase_strictD P v (H.deriv i)) (half_pos e)
  obtain ⟨V,a,k⟩ := square_nhds (eventually_all.mpr h)
  have c := continuous_fst.tendsto (x,v)
  have o (p : E × ℂ) (hp : p.1 ∈ U) : M.D.Ortho (M.val p) := Model.ortho (b.ortho _ hp) p.2
  refine ⟨_,inter_mem a (c.eventually (inter_mem u H.lift)),⟨fun y hy => o y hy.2.1,?_⟩⟩
  intro y hy z hz i w hw ne
  have l := b.est _ hy.2.1 _ hz.2.1 i w hw ne
  have d := k _ hy.1 _ hz.1 i
  have eq (p : E × ℂ) (hp : p.1 ∈ U) (q : M.w i p.1 = phase P (H.r i p.1)) :
      logN (M.val p) w = logN (M.N p.1) w + L i p := by
    have s := ((b.ortho _ hp).rescaled (fun j => ⟪p.2,M.w j p.1⟫)).2.log hw ne
    rw [q] at s
    exact s
  rw [eq y hy.2.1 (hy.2.2 i),eq z hz.2.1 (hz.2.2 i)]
  change |logN (M.N y.1) w + L i y - (logN (M.N z.1) w + L i z) -
    (H.α i (y.1 - z.1) + T i (y-z))| ≤ _
  rw [add_sub_add_comm,add_sub_add_comm]
  rw [Real.norm_eq_abs] at d
  exact (abs_add_le _ _).trans ((add_le_add
    (l.trans (mul_le_mul_of_nonneg_left (norm_fst_le (y-z)) (half_pos e).le)) d).trans_eq
      (by ring))

def speed (v : ℂ) (i : M.ι) : ℝ := ‖H.α i + ⟪v,velocity P (H.r i x)⟫ • H.g i‖

theorem speeds (v : ℂ) : M.Speeds x v (H.speed v) := by
  intro ε e
  obtain ⟨U,u,h⟩ := H.strict_tilted v ε e
  have c : Tendsto (fun y => (y,v)) (𝓝 x) (𝓝 (x,v)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [c.eventually u] with y hy i w hw ne
  have k := h.est _ hy _ (mem_of_mem_nhds u) i w hw ne
  have l := (H.α i + ⟪v,velocity P (H.r i x)⟫ • H.g i).le_opNorm (y-x)
  rw [Real.norm_eq_abs] at l
  change |H.α i (y-x) + ⟪v,velocity P (H.r i x)⟫*H.g i (y-x)| ≤ H.speed v i * ‖y-x‖ at l
  simp only [slope,tilted_apply,Prod.fst_sub,Prod.snd_sub,sub_self,inner_zero_left,add_zero] at k
  rw [← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at k
  rw [dist_eq_norm,add_mul,add_comm (_*_)]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans k)).trans (add_le_add le_rfl l)


theorem tuned {R B θ : ℝ} (p : 0 < P)
    (bd : ∀ i, ‖H.α i‖ ≤ B) (approx : ∀ i, ‖H.α i-H.g i‖ ≤ θ*B) :
    M.Tuned x P R B θ := by
  intro v hv
  refine ⟨H.speed v,H.speeds v,?_,?_⟩
  · rintro rfl i
    simpa only [speed,inner_zero_left,zero_smul,add_zero] using bd i
  rintro r rfl i e
  rw [H.lift.self_of_nhds i] at e
  have f : velocity P (H.r i x) = velocity P r := by rw [velocity,velocity,e]
  have hm : (-1:ℝ) • H.g i = -H.g i := by
    ext t
    change -1 * H.g i t = - H.g i t
    ring
  rw [speed,f,focus_eval p,hm,← sub_eq_add_neg]
  exact approx i


section Complex
attribute [local instance] InnerProductSpace.complexToReal
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {T : Model Y K W n} {y : Y} {δ η : ℝ}

theorem ordered (A : T.Jet y P) (p : 0 < P) (d : 0 < δ) (d' : δ ≤ 1) (u : 0 ≤ η)
    (h : PairControl δ η A.α A.g) (inj : Function.Injective A.α)
    (v : ℂ) (t : ‖v‖ * freq P * η ≤ δ/16) : T.Ordered y v := by
  obtain ⟨e,k,z,s⟩ := h.direction p d d' u inj (fun i => A.r i y) v t
  obtain ⟨ε,w,g⟩ := gap_exists_pos (fun i => A.slope v i e)
  exact ⟨_,ε,s,g,e,k,z,(A.strict_tilted v).sector e w⟩

end Complex

end Jet

end Model

end Tilt
end SphereIntegrality
end
