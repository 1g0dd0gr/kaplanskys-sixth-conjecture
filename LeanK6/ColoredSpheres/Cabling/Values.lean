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

public import LeanK6.ColoredSpheres.Cabling.Weights
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

set_option autoImplicit false

/-! §4.1. The integrals of the weight forms for representations by the
elements of an algebra are elements of the algebra. A representation is
semisimple if every generator fixes a point such that the integral from
one base point to this point vanishes. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

/-- The left regular representation of a homomorphism to an algebra. -/
def regular {G : Type*} [Group G] {B : Type*} [Ring B] [Algebra ℂ B] (ρ : G →* B) :
    G →* Module.End ℂ B := ((Algebra.lmul ℂ B : B →ₐ[ℂ] Module.End ℂ B) : B →* Module.End ℂ B).comp ρ

theorem regular_apply {G : Type*} [Group G] {B : Type*} [Ring B] [Algebra ℂ B] (ρ : G →* B) (g : G)
    (b : B) : regular ρ g b = ρ g*b := rfl

namespace Weights
variable {h : Theory} {r : ℕ} {M : TwistedSpheres h r} (W : Weights M)

section Clutch
variable {B : Type} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B]

/-- The integral of the weight form of a representation by elements of an algebra. -/
def val {m : ℕ} (hm : 2 ≤ m) (ρ : Twisted m r →* B) (x y : M.X m) : B := W.E hm (regular ρ) x y 1

theorem val_left {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (ρ : Twisted n r →* B) (x x' : M.X t) (y : M.X s) :
    W.val ht (ρ.comp (outerHom r e ha (by omega))) x x' =
      W.val hn ρ (M.glue e ha x y) (M.glue e ha x' y) :=
  congrArg (fun T : Module.End ℂ B => T 1) (W.glue_left e ha ht hs hn (regular ρ) x x' y)

theorem val_right {t s n a : ℕ} (e : t+s = n+1) (ha : a < t) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (ρ : Twisted n r →* B) (x : M.X t) (y y' : M.X s) :
    W.val hs (ρ.comp (innerHom r e ha)) y y' = W.val hn ρ (M.glue e ha x y) (M.glue e ha x y') :=
  congrArg (fun T : Module.End ℂ B => T 1) (W.glue_right e ha ht hs hn (regular ρ) x y y')

end Clutch

variable {m : ℕ} (hm : 2 ≤ m)

section Values
variable {B B' : Type} [Ring B] [Algebra ℂ B] [FiniteDimensional ℂ B]
  [Ring B'] [Algebra ℂ B'] [FiniteDimensional ℂ B'] (ρ : Twisted m r →* B)

theorem val_mul (x y : M.X m) (b : B) : W.E hm (regular ρ) x y b = W.val hm ρ x y*b := by
  have := W.natural hm (regular ρ) (regular ρ) (LinearMap.mulRight ℂ b)
    (fun g v => mul_assoc (ρ g) v b) x y 1
  rwa [LinearMap.mulRight_apply,LinearMap.mulRight_apply,one_mul] at this

theorem val_add (x y z : M.X m) : W.val hm ρ x y+W.val hm ρ y z = W.val hm ρ x z :=
  congrArg (fun T : Module.End ℂ B => T 1) (W.add hm (regular ρ) x y z)

theorem val_self (x : M.X m) : W.val hm ρ x x = 0 :=
  congrArg (fun T : Module.End ℂ B => T 1) (W.self hm (regular ρ) x)

theorem val_symm (x y : M.X m) : W.val hm ρ y x = -W.val hm ρ x y :=
  congrArg (fun T : Module.End ℂ B => T 1) (W.symm hm (regular ρ) x y)

theorem val_act (g : Twisted m r) (x y : M.X m) :
    W.val hm ρ (g • x) (g • y) = ρ g*W.val hm ρ x y*ρ g⁻¹ := by
  refine (congrArg (fun T : Module.End ℂ B => T 1) (W.act hm (regular ρ) g x y)).trans ?_
  change ρ g*W.E hm (regular ρ) x y (ρ g⁻¹*1) = _
  rw [val_mul,mul_one,mul_assoc]

/-- The integrals act in the representations of the algebra. -/
theorem val_rep {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : B →ₐ[ℂ] Module.End ℂ V) (σ : Twisted m r →* Module.End ℂ V) (e : ∀ g, σ g = π (ρ g))
    (x y : M.X m) : W.E hm σ x y = π (W.val hm ρ x y) := by
  refine LinearMap.ext fun v => ?_
  have := W.natural hm (regular ρ) σ ((LinearMap.applyₗ v).comp π.toLinearMap) (fun g b => by
    change π (ρ g*b) v = σ g (π b v)
    rw [e,map_mul]; rfl) x y 1
  change W.E hm σ x y (π 1 v) = π (W.val hm ρ x y) v at this
  rwa [map_one] at this

theorem val_map (φ : B →ₐ[ℂ] B') (σ : Twisted m r →* B') (e : ∀ g, σ g = φ (ρ g)) (x y : M.X m) :
    W.val hm σ x y = φ (W.val hm ρ x y) := by
  have := W.natural hm (regular ρ) (regular σ) φ.toLinearMap (fun g b => by
    change φ (ρ g*b) = σ g*φ b
    rw [e,map_mul]) x y 1
  change W.E hm (regular σ) x y (φ 1) = φ (W.val hm ρ x y) at this
  rwa [map_one] at this

/-- An element which commutes with the group commutes with the integrals. -/
theorem val_commute {b : B} (hb : ∀ g, Commute b (ρ g)) (x y : M.X m) :
    Commute b (W.val hm ρ x y) := by
  have := W.natural hm (regular ρ) (regular ρ) (LinearMap.mulLeft ℂ b) (fun g v => by
    change b*(ρ g*v) = ρ g*(b*v)
    rw [← mul_assoc,(hb g).eq,mul_assoc]) x y 1
  rw [LinearMap.mulLeft_apply,LinearMap.mulLeft_apply,mul_one,val_mul] at this
  exact this.symm

end Values

section Criterion

/-- The kernel of an equivariant projection has a stable complement. -/
theorem split_of_fixed {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V)
    (Y : Submodule ℂ V) (P : Module.End ℂ V) (hP : ∀ g, ρ g*P = P*ρ g) (h₁ : ∀ v ∈ Y, P v = 0)
    (h₂ : ∀ v, P v-v ∈ Y) : ∃ U : Submodule ℂ V, IsCompl Y U ∧ ∀ g x, x ∈ U → ρ g x ∈ U := by
  have twice : ∀ v, P (P v) = P v := fun v => by
    have := h₁ _ (h₂ v)
    rwa [map_sub,sub_eq_zero] at this
  refine ⟨LinearMap.range P,⟨?_,?_⟩,?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ hx ⟨v,rfl⟩
    rw [← twice,h₁ _ hx]
  · rw [codisjoint_iff,eq_top_iff]
    intro v _
    exact Submodule.mem_sup.mpr ⟨-(P v-v),Y.neg_mem (h₂ v),P v,⟨v,rfl⟩,by abel⟩
  · rintro g _ ⟨v,rfl⟩
    exact ⟨ρ g v,(congrArg (fun T : Module.End ℂ V => T v) (hP g)).symm⟩

/-- A representation is semisimple if the group is generated by elements which fix a point at
integral zero from the base point. -/
theorem semisimple_of_fixed (x₀ : M.X m) (S : Set (Twisted m r)) (hS : Subgroup.closure S = ⊤) :
    ∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Twisted m r →* Module.End ℂ V), Module.finrank ℂ V = d →
        (∀ g ∈ S, ∃ x, g • x = x ∧ W.E hm ρ x₀ x = 0) → Semisimple ρ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ ρ hd fix Y hY
  by_cases bot : Y = ⊥
  · subst bot
    exact ⟨⊤,isCompl_bot_top,fun _ _ _ => Submodule.mem_top⟩
  by_cases top : Y = ⊤
  · subst top
    exact ⟨⊥,isCompl_top_bot,fun g x hx => by
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx,map_zero]⟩
  -- the representations on the subspace and on the quotient
  let ρ₁ : Twisted m r →* Module.End ℂ Y := {
    toFun := fun g => (ρ g).restrict fun x hx => hY g x hx
    map_one' := LinearMap.ext fun x => Subtype.ext
      (congrArg (fun T : Module.End ℂ V => T x) (map_one ρ))
    map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext
      (congrArg (fun T : Module.End ℂ V => T x) (map_mul ρ g h)) }
  let ρ₂ : Twisted m r →* Module.End ℂ (V ⧸ Y) := {
    toFun := fun g => Y.mapQ Y (ρ g) fun x hx => hY g x hx
    map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      congrArg (fun T : Module.End ℂ V => Y.mkQ (T x)) (map_one ρ))
    map_mul' := fun g h => Submodule.linearMap_qext _ (LinearMap.ext fun x =>
      congrArg (fun T : Module.End ℂ V => Y.mkQ (T x)) (map_mul ρ g h)) }
  have m₁ : ∀ g u, Y.subtype (ρ₁ g u) = ρ g (Y.subtype u) := fun g u => rfl
  have m₂ : ∀ g v, Y.mkQ (ρ g v) = ρ₂ g (Y.mkQ v) := fun g v => rfl
  have s₁ : Semisimple ρ₁ := by
    refine ih _ ?_ Y ρ₁ rfl fun g hg => ?_
    · rw [← hd]; exact Submodule.finrank_lt top
    · obtain ⟨x,hx,z⟩ := fix g hg
      refine ⟨x,hx,LinearMap.ext fun u => Subtype.ext ?_⟩
      have := W.natural hm ρ₁ ρ Y.subtype m₁ x₀ x u
      rw [z] at this
      exact this.symm
  have s₂ : Semisimple ρ₂ := by
    refine ih _ ?_ (V ⧸ Y) ρ₂ rfl fun g hg => ?_
    · rw [← hd]
      have := Submodule.finrank_quotient_add_finrank Y
      have pos : 0 < Module.finrank ℂ Y := Submodule.one_le_finrank_iff.mpr bot
      omega
    · obtain ⟨x,hx,z⟩ := fix g hg
      refine ⟨x,hx,Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)⟩
      have := W.natural hm ρ ρ₂ Y.mkQ m₂ x₀ x v
      rw [z] at this
      exact this
  obtain ⟨P,eP,P₁,P₂,dP⟩ := W.two hm ρ₁ ρ ρ₂ Y.subtype Y.mkQ Y.injective_subtype
    Y.mkQ_surjective (fun v => by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩) m₁ m₂ s₁ s₂
  have comm : ∀ g, ρ g*P x₀ = P x₀*ρ g := fun g => by
    have mem : g ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top g
    induction mem using Subgroup.closure_induction with
    | mem g hg =>
        obtain ⟨x,hx,z⟩ := fix g hg
        have base : P x = P x₀ := by
          have := dP x₀ x
          rwa [z,neg_zero,sub_eq_zero] at this
        have := eP g x
        rw [hx,base] at this
        calc ρ g*P x₀ = ρ g*P x₀*(ρ g⁻¹*ρ g) := by rw [← map_mul,inv_mul_cancel,map_one,mul_one]
          _ = P x₀*ρ g := by rw [← mul_assoc,← this]
    | one => rw [map_one,one_mul,mul_one]
    | mul a b _ _ ha hb => rw [map_mul,mul_assoc,hb,← mul_assoc,ha,mul_assoc]
    | inv a _ ha =>
        calc ρ a⁻¹*P x₀ = ρ a⁻¹*(P x₀*ρ a)*ρ a⁻¹ := by
              rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
          _ = P x₀*ρ a⁻¹ := by
              rw [← ha,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  refine split_of_fixed ρ Y (P x₀) comm (fun v hv => P₁ x₀ ⟨v,hv⟩) fun v => ?_
  have := P₂ x₀ v
  rwa [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at this
end Criterion
end Weights
end LeanK6.PeriodMaps.Harmonic
end
