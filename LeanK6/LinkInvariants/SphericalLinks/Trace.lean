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

public import LeanK6.LinkInvariants.SphericalLinks.Empty
public import LeanK6.LinkInvariants.ClosedBraids.Evaluation
public import LeanK6.LinkInvariants.Framing.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open LeanK6.PeriodMaps.Sphere.Geo
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem trace_of_braid {p : List (Fin n)} {S : Stereo} {u : Script p p}
    {D : FramedLink (Fin n)} (h : Realizes S u D) :
    D.value (Code.simple ρ) T hs ρ =
      ClosedBraids.term ρ T ⟨p,artin p (loopClass u)⟩ :=
  h.trace_from_sections ρ T hs (code_colored u) h.sections.sections

theorem oriented_braid (U : Framing.OrientedLink (Fin n)) :
    ∃ (S : Stereo) (q : List (Fin n)) (u : Script q q),
      Realizes S u (Closure.close u.draw) ∧ U = Framing.forget (Closure.close u.draw) ∧
      ∀ D : FramedLink (Fin n), Framing.forget D = U →
        ∃ z : K, Framing.TwistProduct ρ T hs z ∧
          D.value (Code.simple ρ) T hs ρ = z * ClosedBraids.term ρ T ⟨q,artin q (loopClass u)⟩ := by
  obtain ⟨E,rfl⟩ := Framing.onto U
  obtain ⟨S,q,u,_,e,hr⟩ := braid_closure_spatial E
  refine ⟨S,q,u,e ▸ hr,congrArg Framing.forget e,fun D hD => ?_⟩
  obtain ⟨z,hz,r⟩ := Framing.change ρ T hs D E hD
  exact ⟨z,hz,r.trans (congrArg (z * ·) (trace_of_braid ρ T hs hr))⟩

theorem oriented_trace (U : Framing.OrientedLink (Fin n)) :
    ∃ (S : Stereo) (q : List (Fin n)) (u : Script q q) (l : ℕ),
      Realizes S u (Closure.close u.draw) ∧ U = Framing.forget (Closure.close u.draw) ∧
      0 < l ∧ artin q (loopClass u) ^ l ∈ DiskBraids.pure (DiskBraids.colored q) ∧
      ∀ D : FramedLink (Fin n), Framing.forget D = U →
        ∃ (z : K) (r : ℕ), Framing.TwistProduct ρ T hs z ∧ 0 < r ∧ z ^ r = 1 ∧
          D.value (Code.simple ρ) T hs ρ =
            z * ∑ i, (d i : K) * LinearMap.trace K _ (postcompositionAction ρ T i q (artin q (loopClass u))) := by
  obtain ⟨S,q,u,hr,he,ht⟩ := oriented_braid ρ T hs U
  obtain ⟨l,hl,hp⟩ := exists_positive_pure_power q (artin q (loopClass u))
  refine ⟨S,q,u,l,hr,he,hl,hp,fun D hD => ?_⟩
  obtain ⟨z,hz,h⟩ := ht D hD
  obtain ⟨r,hpos,htor⟩ := hz.torsion
  exact ⟨z,r,hz,hpos,htor,h.trans (congrArg (z * ·) (loop_trace ρ T q _))⟩

end LeanK6.Divisibility.SphericalLinks
end

