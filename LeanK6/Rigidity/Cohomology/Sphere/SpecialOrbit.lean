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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialSimplyConnected
public import LeanK6.Rigidity.Cohomology.Sphere.EndpointRoutes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Simple connectivity of the complex special linear group identifies the endpoint group
of the diagonal sphere model with that of the framed factor.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Special
open Endpoint
set_option maxHeartbeats 850000

variable {J : Type} [Fintype J] [DecidableEq J]
  (P : Subgroup (Equiv.Perm J)) {F : Type} [TopologicalSpace F]

def signOn : P →* SL J := sign_embed.comp P.subtype

theorem signOn_injective : Function.Injective (signOn P) :=
  sign_embed_injective.comp Subtype.val_injective

def decor : Action P (SL J) := Action.leftRegular P (SL J) (signOn P)

def sphereAction (A : Action P F) : Action P (F × SL J) := A.prod (decor P)

theorem sphereAction_apply (A : Action P F) (p : P) (x : F × SL J) :
    (sphereAction P A).move p x = (A.move p x.1,sign_embed (p.val⁻¹) * x.2) := rfl

theorem sphereAction_free (A : Action P F) (p : P) (x : F × SL J)
    (h : (sphereAction P A).move p x = x) : p = 1 :=
  Action.leftRegular_free P (SL J) (signOn P) (signOn_injective P) p x.2 (congrArg Prod.snd h)

def sphereDeck (A : Action P F) : Deck (sphereAction P A).project P :=
  (sphereAction P A).deck (sphereAction_free P A)

theorem hausdorff_SL : T2Space (SL J) :=
  inferInstanceAs (T2Space {M : Matrix (Option J) (Option J) ℂ // M.det = 1})

theorem project_covering [T2Space F] (A : Action P F) :
    IsCoveringMap (sphereAction P A).project := by
  letI := hausdorff_SL (J:=J)
  exact (sphereDeck P A).covering

def endpoint [T2Space F] (A : Action P F) (x : F) (y : SL J) :
    FundamentalGroup (sphereAction P A).Space ((sphereAction P A).project (x,y)) ≃* A.Routes x := by
  letI := hausdorff_SL (J:=J)
  letI := option_simply_connected J
  exact faithfulOrbitMulEquiv A (signOn P) (signOn_injective P) x y

end LeanK6.PeriodMaps.Sphere.Geo.Special
end
