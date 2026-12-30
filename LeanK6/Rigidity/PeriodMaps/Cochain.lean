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

public import LeanK6.Rigidity.PeriodMaps.Obstruction
public import LeanK6.Rigidity.PeriodMaps.Rigidity
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Low-degree comparison and the boundary condition

The quotient of cocycles by coboundaries computes ordinary group H¹
with the sign convention of the paper.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Cochain

open LinearMap

variable {K E D G H I : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup D] [Module K D] [Group G] [Group H]

def Z (ρ : G →* Module.End K E) : Submodule K (G → E) where
  carrier := {b | ∀ g h, b (g*h) = b g + ρ g (b h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro a b ha hb g h
    simp only [Pi.add_apply, ha g h, hb g h, map_add]
    abel
  smul_mem' := by
    intro c b hb g h
    simp only [Pi.smul_apply, hb g h, map_smul, smul_add]

variable (ρ : G →* Module.End K E)

def diff : E →ₗ[K] Z ρ where
  toFun v := ⟨fun g => v - ρ g v, fun g h => by
    simp only [map_mul, mul_apply_eq_comp, map_sub]; abel⟩
  map_add' x y := by
    apply Subtype.ext
    funext g
    change x + y - ρ g (x+y) = (x - ρ g x) + (y - ρ g y)
    rw [map_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    funext g
    change c • x - ρ g (c • x) = c • (x - ρ g x)
    rw [map_smul,smul_sub]

abbrev H1 := Z ρ ⧸ LinearMap.range (diff ρ)

def rep (b : Z ρ) : Period K G E := ⟨ρ,b.val,b.property⟩

def cls (p : Period K G E) : H1 p.T :=
  Submodule.Quotient.mk (⟨p.b,p.cross⟩ : Z p.T)

theorem class_zero (p : Period K G E) : cls p = 0 ↔ p.Principal := by
  rw [cls,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,fun g => (congrFun (congrArg Subtype.val h) g).symm⟩
  · rintro ⟨x,h⟩
    exact ⟨x,Subtype.ext (funext (fun g => (h g).symm))⟩

theorem rigid_iff : Rigid ρ ↔ Subsingleton (H1 ρ) := by
  constructor
  · intro h
    have zero (x : H1 ρ) : x = 0 := by
      obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (class_zero (rep ρ b)).mpr (h _ rfl)
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  · intro hs p hp
    subst ρ
    exact (class_zero p).mp (Subsingleton.elim _ _)

def resZ (f : H →* G) : Z ρ →ₗ[K] Z (ρ.comp f) where
  toFun b := ⟨b.val ∘ f, fun g h => by
    simp only [Function.comp_apply,map_mul,MonoidHom.comp_apply]
    exact b.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrict (f : H →* G) : H1 ρ →ₗ[K] H1 (ρ.comp f) :=
  Submodule.mapQ _ _ (resZ ρ f) (by
    rintro b ⟨v,rfl⟩
    exact ⟨v,rfl⟩)

theorem restriction_zero (p : Period K G E) (f : H →* G) :
    restrict p.T f (cls p) = 0 ↔ (p.pull f).Principal :=
  class_zero (p.pull f)

/-- All classes invisible on a specified collection of local groups. -/
def localKernel {J : I → Type*} [∀ i, Group (J i)] (f : ∀ i, J i →* G) :
    Submodule K (H1 ρ) := ⨅ i, LinearMap.ker (restrict ρ (f i))

theorem in_localKernel (p : Period K G E) {J : I → Type*} [∀ i, Group (J i)]
    (f : ∀ i, J i →* G) :
    cls p ∈ localKernel p.T f ↔ ∀ i, (p.pull (f i)).Principal := by
  rw [localKernel, Submodule.mem_iInf]
  exact forall_congr' (fun i => (LinearMap.mem_ker.trans (restriction_zero p (f i))))

/-- The local image condition only needs one ramified representative per
conjugacy class of twist. Distinct twists can be represented on different
local charts. -/
def Sees (s : Set G) {J : I → Type*} [∀ i, Group (J i)] (f : ∀ i, J i →* G) : Prop :=
  ∀ t ∈ s, ∃ (i : I) (x : J i) (g : G) (m : ℕ), m ≠ 0 ∧ g * f i x * g⁻¹ = t ^ m

theorem local_zero (p : Period K G E) {J : I → Type*} [∀ i, Group (J i)]
    (f : ∀ i, J i →* G) (s : Set G) (sees : Sees s f) (h : cls p ∈ localKernel p.T f) :
    LocalZero p s := by
  intro t ht
  obtain ⟨i,x,g,m,hm,eq⟩ := sees t ht
  obtain ⟨v,hv⟩ := ((p.pull (f i)).principal_iff).mp ((in_localKernel p f).mp h i)
  have hfix : p.act (t^m) (p.act g v) = p.act g v := by
    rw [← eq,p.act_mul,p.act_inv,p.act_mul]
    exact congrArg (p.act g) (hv x)
  refine ⟨m,hm,-p.act g v,?_⟩
  rw [map_neg]
  unfold Period.act at *
  rw [show p.b (t ^ m) = p.T g v + p.b g - p.T (t ^ m) (p.T g v + p.b g) from
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hfix)]
  abel

/-- In §4.6, rigidity of the twist quotient gives injectivity of the restriction map on H¹
computed by crossed homomorphisms. -/
theorem localKernel_zero [CharZero K] (s : Set G) (r : ℕ)
    (N : Subgroup G) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (τ : (G ⧸ N) →* Module.End K D) (rigid : Rigid τ)
    (inc : Summand ρ (τ.comp (QuotientGroup.mk' N)))
    {J : I → Type*} [∀ i, Group (J i)] (f : ∀ i, J i →* G)
    (sees : Sees s f) : localKernel ρ f = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (class_zero (rep ρ b)).mpr (principal_of_local s r N rels ord τ rigid
    (rep ρ b) inc (local_zero _ f s sees hx))

open Node Four

/-- In dimension one a semisimple rank-one system can have a nonzero
kernel for the restriction map on H¹. The same example works for every
choice of lift correction at infinity. -/
theorem four_kernel_nonzero (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ p : Period K (Framed 3) K, p.SplitAction ∧
      (∀ i, p.T (rotation 3 i) = 1) ∧
      ∀ δ : Frames 3 4,
        localKernel p.T (fun c : Cusp => includeEdge (loop δ c) (loop_power δ c)) ≠ ⊥ := by
  obtain ⟨p,sem,mark,h,hn⟩ := no_boundary_detection K
  refine ⟨p,sem,mark,fun δ eq => hn ((class_zero p).mp ?_)⟩
  have hm := (in_localKernel p
    (fun c : Cusp => includeEdge (loop δ c) (loop_power δ c))).mpr (h δ)
  rwa [eq,Submodule.mem_bot] at hm

end LeanK6.PeriodMaps.Cochain
