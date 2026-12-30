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
The regular module is a direct summand of every nonzero local module in the maximal case.
-/
module

public import LeanK6.ColoredSpheres.InvariantHomology.LocalCategory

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

namespace RightAction
universe w
variable {A U V : Type w} [Ring A] [Algebra k A] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]
  {ρ : J →ₐ[k] Module.End k A} {α : J →ₐ[k] Module.End k U} {β : J →ₐ[k] Module.End k V}
  {T : Crossing k J}

variable (M : RightAction ρ α)

def identity : M.Hom M :=
  ⟨LinearMap.id,fun _ _ => rfl,fun _ _ => rfl⟩

section
variable (H : ConnectedEtale ρ T)

/-- The regular module in the category of right modules over A. -/
def regular : RightAction ρ ρ where
  act := LinearMap.mul k A
  unit := mul_one
  assoc := mul_assoc
  compat := H.mult

theorem regular_local : (regular H).Local T :=
  (regular H).local_iff.mpr (Channel.sum_turn ρ T H.braided)

/-- An invariant vector defines a map from the regular module. -/
def orbit (x : invSpace α) : (regular H).Hom M :=
  ⟨M.act x.val,fun g a => (M.fixed_action x a g).symm,fun a b => (M.assoc _ a b).symm⟩

theorem orbit_mono_on_invariants (x : invSpace α) (hx : x ≠ 0) :
    LinearMap.ker ((regular H).restrict M (M.orbit H x)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨c,hc⟩ := H.connected a a.property
  have he := congrArg Subtype.val ha
  change M.act x.val a.val = 0 at he
  rw [hc,map_smul,M.unit] at he
  have c0 : c = 0 := (smul_eq_zero.mp he).resolve_right (fun h => hx (Subtype.ext h))
  exact Subtype.ext (hc.trans (by rw [c0,zero_smul]; rfl))
end

variable [CharZero k] [IsAlgClosed k] [Nontrivial A] [Module.Finite k A]
  [Module.Finite k J] [IsSemisimpleRing J]
  (H : ConnectedEtale ρ T) (hs : Function.Involutive (antipode k (A:=J)))
  (ht : Function.Surjective T.drinfeld)
  (maximal : finrank k J ≤ (finrank k A)^2)

variable [Module.Finite k U]

include H hs ht maximal in
/-- Translate full faithfulness of the inverse equivalence to linear maps. -/
theorem local_bijective [Module.Finite k V] (N : RightAction ρ β)
    (hM : M.Local T) (hN : N.Local T) : Function.Bijective (M.restrict N) := by
  let X : LocalModule ρ T := ⟨FGModuleCat.of k U,α,M,hM⟩
  let Y : LocalModule ρ T := ⟨FGModuleCat.of k V,β,N,hN⟩
  let E := LocalModule.equivalence H hs ht maximal
  constructor
  · intro f g h
    exact E.fullyFaithfulInverse.map_injective (X:=X) (Y:=Y)
      (f:=f) (g:=g) (FGModuleCat.hom_ext h)
  · intro f
    obtain ⟨g,hg⟩ := E.fullyFaithfulInverse.map_surjective (X:=X) (Y:=Y)
      (FGModuleCat.ofHom f)
    exact ⟨g,congrArg (fun h => h.hom.hom) hg⟩

include H hs ht maximal in
/-- Faithfulness detects nonzero local modules. -/
theorem nonzero_fixed (hM : M.Local T) (z : U) (hz : z ≠ 0) :
    ∃ x : invSpace α, x ≠ 0 := by
  by_contra! h
  have he : M.identity = 0 := by
    apply (M.local_bijective H hs ht maximal M hM hM).1
    apply LinearMap.ext
    intro x
    exact (h _).trans (h _).symm
  exact hz (LinearMap.congr_fun (congrArg Subtype.val he) z)

include hs ht maximal in
/-- In the maximal case a nonzero local module contains the regular
module as a summand. The splitting on invariant spaces lifts by fullness. -/
theorem contains_regular (hM : M.Local T) (z : U) (hz : z ≠ 0) :
    ∃ f : (regular H).Hom M, ∃ g : M.Hom (regular H), g.val.comp f.val = LinearMap.id := by
  obtain ⟨x,hx⟩ := M.nonzero_fixed H hs ht maximal hM z hz
  let f := M.orbit H x
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective _
    (M.orbit_mono_on_invariants H x hx)
  obtain ⟨g,hg⟩ := (M.local_bijective H hs ht maximal (regular H) hM (regular_local H)).2 p
  let gf : (regular H).Hom (regular H) :=
    ⟨g.val.comp f.val,comp_mem _ _ _ g.property f.property⟩
  have he : gf = (regular H).identity := by
    apply ((regular H).local_bijective H hs ht maximal (regular H)
      (regular_local H) (regular_local H)).1
    change (M.restrict (regular H) g).comp ((regular H).restrict M f) = LinearMap.id
    rw [hg]
    exact hp
  exact ⟨f,g,congrArg Subtype.val he⟩

end RightAction
end Divisibility.InvariantHomology
