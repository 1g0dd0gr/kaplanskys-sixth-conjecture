/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
/-
The regular summand of a nonzero conormal module supplies a nonzero invariant class.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.ConormalLocal
public import LeanK6.ColoredSpheres.InvariantHomology.Regular

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.InvariantIntegral LeanK6.TraceBounds.Diagonal LeanK6.TraceBounds.AntipodeTrace
open LeanK6.ColoredSpheres.Braid.Tails
variable {k J : Type*} [Field k] [Ring J] [HopfAlgebra k J]

namespace Conormal
universe w
variable {F A : Type w} [Ring F] [Algebra k F] [Ring A] [Algebra k A]
  {σ : J →ₐ[k] Module.End k F} {ρ : J →ₐ[k] Module.End k A} {T : Crossing k J}
  (q : F →ₐ[k] A)
variable (hq : Function.Surjective q)
variable (he : Equivariant σ ρ q.toLinearMap) (hm : MultActionCompat σ)
variable [Module.Finite k F] [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A]
  [Module.Finite k J] [IsSemisimpleRing J]
  (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

include he hm hq H hs ht maximal in
/-- If F/K is maximal connected étale and K/K² ≠ 0, the class of the
unit in the regular summand gives a nonzero invariant in K/K². -/
theorem invariant_of_local (hM : (moduleAction q hq he hm).Local T)
    {z : F} (hz : q z = 0)
    (hz' : z ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom) :
    ∃ y, q y = 0 ∧ y ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom ∧
      ∀ h : J, σ h y - counit (R:=k) h • y ∈ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom := by
  let M := moduleAction q hq he hm
  have zn : cls q ⟨z,hz⟩ ≠ 0 := fun h => hz' ((cls_zero q).mp h)
  obtain ⟨f,g,e⟩ := M.contains_regular H hs ht maximal hM _ zn
  have hn : f.val 1 ≠ 0 := by
    intro eq
    have h := LinearMap.congr_fun e 1
    rw [LinearMap.comp_apply,eq,map_zero,LinearMap.id_apply] at h
    exact one_ne_zero h.symm
  obtain ⟨x,hx⟩ := (square q).mkQ_surjective (f.val 1)
  change cls q x = f.val 1 at hx
  refine ⟨x.val,x.property,fun h => hn (hx.symm.trans ((cls_zero q).mpr h)),?_⟩
  intro h
  have eq : rep q he hm h (cls q x) = counit (R:=k) h • cls q x := by
    rw [hx,← f.property.1 h,H.unit,map_smul]
  rw [rep_cls,← map_smul] at eq
  exact (cls_eq q).mp eq

include he hm hq H hs ht maximal in
theorem invariant (hb : Channel.Braided σ T) {z : F} (hz : q z = 0)
    (hz' : z ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom) :
    ∃ y, q y = 0 ∧ y ∉ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom ∧
      ∀ h : J, σ h y - counit (R:=k) h • y ∈ RingHom.ker q.toRingHom * RingHom.ker q.toRingHom := by
  exact invariant_of_local q hq he hm H hs ht maximal (local_action q hq he hm hb) hz hz'

end Conormal
end Divisibility.InvariantHomology
