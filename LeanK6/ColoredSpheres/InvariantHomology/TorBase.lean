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

public import LeanK6.ColoredSpheres.InvariantHomology.Compare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 70000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology.Outside
open Module LinearMap TensorProduct
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar
open scoped LeanK6.ColoredSpheres.Bar
universe u v

set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule
variable (k : Type u) {R B A : Type v} [Field k] [CommRing R] [Algebra k R]
  [Ring B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
  [Ring A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  (S : Submonoid R) (j : B →ₐ[R] A) [IsLocalizedModule S j.toLinearMap]
local notation "T" => B ⊗[k] Bᵐᵒᵖ
local notation "L" => A ⊗[k] Aᵐᵒᵖ

local notation "φ" => AlgHom.toRingHom (joint k j)
variable {P Q : ℕ → Type v}
  [∀ i, AddCommGroup (P i)] [∀ i, Module (B ⊗[k] Bᵐᵒᵖ) (P i)]
  [∀ i, Module k (P i)] [∀ i, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (P i)]
  [∀ i, AddCommGroup (Q i)] [∀ i, Module (A ⊗[k] Aᵐᵒᵖ) (Q i)]
  [∀ i, Module k (Q i)] [∀ i, IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (Q i)]
  (d : ∀ n, P (n+1) →ₗ[B ⊗[k] Bᵐᵒᵖ] P n)
  (b : ∀ n, Q (n+1) →ₗ[A ⊗[k] Aᵐᵒᵖ] Q n)
  (f : ∀ n, P n →ₛₗ[(joint k j).toRingHom] Q n)
  (comm : ∀ n x, b n (f (n+1) x) = f n (d n x))

include comm in
omit [IsLocalizedModule S j.toLinearMap] in
theorem induce_chain (i : ℕ) (x : Tens k T B (P (i+1))) :
    tensR k R A (b i) (induce k j (f (i+1)) x) =
    induce k j (f i) (tensR k R B (d i) x) := by
  induction x using pairs_induction k with
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure u y =>
    change tens k A _ (induce k j _ (Bar.pair T k u y)) =
      induce k j _ (tens k B _ (Bar.pair T k u y))
    rw [induce_pair,tens_pair,tens_pair,induce_pair,comm]

def torMap (n : ℕ) : homolog k R B d n →ₗ[R] homolog k R A b n :=
  Complex.onH (R:=R) (X:=fun i => Tens k T B (P i)) (Y:=fun i => Tens k L A (Q i))
    (fun i => tensR k R B (d i)) (fun i => tensR k R A (b i))
    (fun i => induce k j (f i)) (induce_chain k j d b f comm) n

include comm in
omit [∀ i, Module k (P i)] [∀ i, IsScalarTower k (B ⊗[k] Bᵐᵒᵖ) (P i)]
    [∀ i, Module k (Q i)] [∀ i, IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) (Q i)] in
theorem extend_chain (i : ℕ) :
    (b i).comp (extend k S j (f (i+1))) = (extend k S j (f i)).comp (locL k S j (d i)) := by
  apply space_ext k S j
  intro x
  rw [comp_apply,comp_apply,extend_base,locL_base,extend_base,comm]

theorem outer_localized (n : ℕ) :
    IsLocalizedModule S (torMap (P:=P) (Q:=fun i => Space k S j (P i)) k j d (fun i => locL k S j (d i))
      (fun i => base k S j (P i)) (fun i => locL_base k S j (d i)) n) := by
  let : ∀ i, IsLocalizedModule S (induce k j (base k S j (P i))) := fun i =>
    localized_tensor k S j (P i)
  exact Complex.homology_localized (R:=R) (X:=fun i => Tens k T B (P i))
    (Y:=fun i => Tens k L A (Space k S j (P i))) (fun i => tensR k R B (d i))
    (fun i => tensR k R A (locL k S j (d i))) (fun i => induce k j (base k S j (P i)))
    (fun i => induce_nat k S j (d i)) S n

theorem factor_tor (n : ℕ) :
    torMap k j d b f comm n =
    (Resolution.onTor (P:=fun i => Space k S j (P i)) (Q:=Q) (fun i => locL k S j (d i)) b (fun i => extend k S j (f i))
      (extend_chain k S j d b f comm) k R A n).comp
      (torMap (P:=P) (Q:=fun i => Space k S j (P i)) k j d (fun i => locL k S j (d i))
        (fun i => base k S j (P i)) (fun i => locL_base k S j (d i)) n) := by
  have h (x : Tens k T B (P (n+1))) : induce k j (f (n+1)) x =
      tensR k R A (extend k S j (f (n+1))) (induce k j (base k S j (P (n+1))) x) := by
    induction x using pairs_induction k with
    | add x y hx hy => simp only [map_add,hx,hy]
    | pure u y =>
      change _ = tens k A _ (induce k j _ (Bar.pair T k u y))
      rw [induce_pair,induce_pair,tens_pair,extend_base]
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    apply congrArg (Submodule.Quotient.mk (p:=bdR k R A b n))
    apply Subtype.ext
    exact h x.val

/-- A chain comparison inducing an isomorphism on the localized augmentations
identifies the localization of Tor with Tor of the local resolutions. -/
theorem tor_localization [∀ i : ℕ, Projective T (P (i+1))] [∀ i : ℕ, Projective L (Q (i+1))]
    (onto : Function.Surjective (d 0))
    (ep : ∀ i, range (loc k S B (d (i+1))) = ker (loc k S B (d i)))
    (eq : ∀ i, range (b (i+1)) = ker (b i))
    (aug : Function.Bijective (extend k S j (f 0))) (n : ℕ) :
    IsLocalizedModule S (torMap k j d b f comm n) := by
  have hp (i : ℕ) : range (locL k S j (d (i+1))) = ker (locL k S j (d i)) := by
    apply SetLike.ext
    intro x
    exact SetLike.ext_iff.mp (ep i) (show At k S B (P (i+1)) from x)
  have bij := Resolution.bijective (P:=fun i => Space k S j (P i)) (Q:=Q)
    (fun i => locL k S j (d i)) b (fun i => extend k S j (f i))
    (extend_chain k S j d b f comm) (loc_onto k S B _ onto) hp eq k R A aug n
  rw [factor_tor k S j d b f comm]
  exact (IsLocalizedModule.comp_iff_of_bijective_left S _ bij).mpr (outer_localized k S j d n)

end Divisibility.InvariantHomology.Outside
