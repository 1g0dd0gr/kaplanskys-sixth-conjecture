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

public import LeanK6.Rigidity.PeriodMaps.Canonical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000
set_option synthInstance.maxSize 5500

/-! §4.1. Naturality of lifts under isomorphisms on a direct sum
gives naturality for a general coefficient morphism. The two components
are written in the parallel frames of the two summands. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Cochain

variable {k G E D X : Type*} [Field k] [Group G]
  [AddCommGroup E] [Module k E] [AddCommGroup D] [Module k D]
  {ρ : G →* Module.End k E} {σ : G →* Module.End k D}
  (A : H1 ρ →ₗ[k] X → E) (B : H1 σ →ₗ[k] X → D)

/-- Taking the canonical lift componentwise commutes with all flat
automorphisms of the sum. In degree one the classes are represented
by pairs of crossed homomorphisms. -/
def SumNatural : Prop :=
  ∀ (F : (E × D) ≃ₗ[k] (E × D)),
    (∀ (g : G) (x : E × D), F (ρ g x.1, σ g x.2) = (ρ g (F x).1, σ g (F x).2)) →
    ∀ (a : Z ρ) (b : Z σ) (c : Z ρ) (d : Z σ),
      (∀ g, (c.val g, d.val g) = F (a.val g, b.val g)) →
      ∀ t, (A (Submodule.Quotient.mk c) t, B (Submodule.Quotient.mk d) t) =
        F (A (Submodule.Quotient.mk a) t, B (Submodule.Quotient.mk b) t)

def sumShear (f : E →ₗ[k] D) : (E × D) ≃ₗ[k] (E × D) where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv x := Prod.ext rfl (sub_add_cancel _ _)
  map_add' x y := by
    refine Prod.ext rfl ?_
    change x.2 + y.2 + f (x.1 + y.1) = x.2 + f x.1 + (y.2 + f y.1)
    rw [map_add, add_add_add_comm]
  map_smul' c x := by
    refine Prod.ext rfl ?_
    change c • x.2 + f (c • x.1) = c • (x.2 + f x.1)
    rw [map_smul, smul_add]

variable {A B}

theorem SumNatural.shear (n : SumNatural A B) (f : E →ₗ[k] D)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (a : H1 ρ) (b : H1 σ) (t : X) :
    B (b + mapH ρ σ f hf a) t = B b t + f (A a t) := by
  have eq (g : G) (x : E × D) : sumShear f (ρ g x.1, σ g x.2) =
      (ρ g (sumShear f x).1, σ g (sumShear f x).2) := by
    refine Prod.ext rfl ?_
    change σ g x.2 + f (ρ g x.1) = σ g (x.2 + f x.1)
    rw [map_add, hf]
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg Prod.snd (n (sumShear f) eq u v u (v + mapZ ρ σ f hf u) (fun _ => rfl) t)

theorem SumNatural.map (n : SumNatural A B) (f : E →ₗ[k] D)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) (a : H1 ρ) (t : X) :
    B (mapH ρ σ f hf a) t = f (A a t) := by
  simpa using n.shear f hf a 0 t

end LeanK6.PeriodMaps.Canonical
end
