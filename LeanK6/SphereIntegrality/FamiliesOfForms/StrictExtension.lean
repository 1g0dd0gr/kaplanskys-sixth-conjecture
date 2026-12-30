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
public import LeanK6.SphereIntegrality.FamiliesOfForms.RegularMean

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
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}
namespace Data
variable {D : Data A}

variable {f g : E → ℂ} {L : FormSpace E}

theorem good_neBot (m : x ∈ D.U) : (𝓝[D.good] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_iff_frequently.mpr (D.freq m))

theorem StrictAlong.limit (h : D.StrictAlong f L x) (m : x ∈ D.U) :
    Tendsto f (𝓝[D.good] x) (𝓝 (limUnder (𝓝[D.good] x) f)) := by
  have := good_neBot m
  suffices c : Cauchy (map f (𝓝[D.good] x)) by
    obtain ⟨b,d⟩ := cauchy_map_iff_exists_tendsto.mp c
    rwa [d.limUnder_eq]
  obtain ⟨r,p,a⟩ := h 1 one_pos
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,fun ε e => ?_⟩
  let δ := ε / 2 / (1 + ‖L‖)
  have t : 0 < δ := by unfold δ; positivity
  refine ⟨f '' ((ball x r ∩ ball x δ) ∩ D.good),
    image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds
      (inter_mem (ball_mem_nhds x p) (ball_mem_nhds x t))) self_mem_nhdsWithin),?_⟩
  rintro _ ⟨y,⟨⟨b,u⟩,k⟩,rfl⟩ _ ⟨z,⟨⟨c,v⟩,l⟩,rfl⟩
  have q := (dist_triangle_right y z x).trans_lt (add_lt_add (mem_ball.mp u) (mem_ball.mp v))
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (norm_le_norm_sub_add (f y - f z) (L (y-z)))
  apply lt_of_le_of_lt (add_le_add (a _ b k _ c l) (L.le_opNorm _))
  rw [← add_mul,← dist_eq_norm,mul_comm,← lt_div_iff₀ (by positivity : 0 < 1 + ‖L‖)]
  rwa [show ε / (1 + ‖L‖) = δ + δ by unfold δ; ring]

theorem StrictAlong.extension (h : D.StrictAlong f L x) (m : x ∈ D.U)
    (a : ∀ᶠ y in 𝓝 x, Tendsto f (𝓝[D.good] y) (𝓝 (g y))) :
    HasStrictFDerivAt g L x := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff,nhds_prod_eq]
  intro ε t
  obtain ⟨r,p,b⟩ := h ε t
  have e := (D.op.eventually_mem m).and (a.and (isOpen_ball.eventually_mem
    (mem_ball_self (x := x) p)))
  filter_upwards [tendsto_fst.eventually e,tendsto_snd.eventually e] with u i j
  rcases u with ⟨y,z⟩
  have := good_neBot i.1
  have := good_neBot j.1
  have hy : Tendsto Prod.fst ((𝓝[D.good] y) ×ˢ (𝓝[D.good] z)) (𝓝[D.good] y) := tendsto_fst
  have hz : Tendsto Prod.snd ((𝓝[D.good] y) ×ˢ (𝓝[D.good] z)) (𝓝[D.good] z) := tendsto_snd
  have ty := hy.mono_right nhdsWithin_le_nhds
  have tz := hz.mono_right nhdsWithin_le_nhds
  have s := ty.sub tz
  apply le_of_tendsto_of_tendsto
    ((((i.2.1.comp hy).sub (j.2.1.comp hz)).sub (L.continuous.continuousAt.tendsto.comp s)).norm)
    (tendsto_const_nhds.mul s.norm)
  filter_upwards [hy.eventually self_mem_nhdsWithin,hz.eventually self_mem_nhdsWithin,
    ty.eventually (isOpen_ball.eventually_mem i.2.2),tz.eventually (isOpen_ball.eventually_mem j.2.2)]
    with v l k d r using b _ d l _ r k

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
