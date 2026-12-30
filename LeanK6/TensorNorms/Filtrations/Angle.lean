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

public import LeanK6.TensorNorms.Filtrations.Diagonal
public import LeanK6.TensorNorms.Filtrations.Maps

@[expose] public section

/-!
# Identifying the determinant loss with the changed flag cell

Let u:A→T and v:B→T be the two inclusions, with T = A+B, and let
p:T→Z identify Z with T/B. The quotient of the restricted A norm
is exactly the quotient by p of the addition norm β on T. Also β and
the inherited norm agree on B. The determinant gap on the single
distinguished cell Z therefore equals the loss on the whole of T.
All references occur in differences on a fixed vector space.
-/

noncomputable section
namespace LeanK6.Flag

open LeanK6.Orthogonal Module
open scoped TensorProduct
variable {K A B T Z : Type*} [Field K] [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B] [AddCommGroup T] [Module K T]
variable [AddCommGroup Z] [Module K Z]
variable {w : AddValuation K (WithTop ℝ)}
variable {γ β : T → WithTop ℝ} {a b : Z → WithTop ℝ}
variable {u : A →ₗ[K] T} {v : B →ₗ[K] T} {p : T →ₗ[K] Z}

def sumNorm (γ : T → WithTop ℝ) (u : A →ₗ[K] T) (v : B →ₗ[K] T) :
    A × B → WithTop ℝ := fun z => min (γ (u z.1)) (γ (v z.2))

theorem sumNorm_le (h : IsNorm w γ)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β) (x : T) :
    β x ≤ γ x := by
  obtain ⟨z,rfl,hz⟩ := (hq x).2
  exact hz.symm.le.trans (h.add _ _)

theorem sumNorm_left (h : IsNorm w γ)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β) (x : A) :
    β (u x) = γ (u x) := by
  refine le_antisymm (sumNorm_le h hq _) ?_
  have hz := hq.le (x,0)
  change min (γ (u x)) (γ (v 0)) ≤ β (u x + v 0) at hz
  simpa only [map_zero,h.zero,add_zero,min_eq_left le_top] using hz

theorem sumNorm_right (h : IsNorm w γ)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β) (y : B) :
    β (v y) = γ (v y) := by
  refine le_antisymm (sumNorm_le h hq _) ?_
  have hz := hq.le (0,y)
  change min (γ (u 0)) (γ (v y)) ≤ β (u 0 + v y) at hz
  simpa only [map_zero,h.zero,zero_add,min_eq_right le_top] using hz

theorem sumNorm_quotient (h : IsNorm w γ)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsQuotient (p.comp u) (γ ∘ u) a) : IsQuotient p β a := by
  have hz (y : B) : p (v y) = 0 :=
    LinearMap.mem_ker.mp (hk ▸ LinearMap.mem_range_self v y)
  intro z
  constructor
  · intro x hx
    obtain ⟨⟨i,j⟩,he,hv⟩ := (hq x).2
    have hip : (p.comp u) i = z := by
      change p (u i) = z
      change u i + v j = x at he
      rw [← he,map_add,hz,add_zero] at hx
      exact hx
    exact hv.symm.le.trans ((min_le_left _ _).trans ((ha z).1 i hip))
  · obtain ⟨i,hi,he⟩ := (ha z).2
    exact ⟨u i,hi,(sumNorm_left h hq i).trans he⟩

variable [FiniteDimensional K T] [FiniteDimensional K B] [FiniteDimensional K Z]
variable (balls : ScalarBalls w) (full : Function.Surjective w)

include balls full

namespace DetLine
variable [FiniteDimensional K A]

omit [FiniteDimensional K B] in
theorem angle (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b)
    {i : Line K (LinearMap.ker (p.comp u))} {j : Line K (LinearMap.ker p)} {z : Line K Z}
    (hi : i ≠ 0) (hj : j ≠ 0) (hz : z ≠ 0) :
    value w γ (glue hT.surjective (j ⊗ₜ[K] z)) +
      value w (fun x : LinearMap.ker (p.comp u) => γ (u x)) i -
      value w (γ ∘ u) (glue hA.surjective (i ⊗ₜ[K] z)) -
      value w (fun y : LinearMap.ker p => γ y) j = volume w γ - volume w β := by
  let e := (LinearEquiv.ofInjective v hv).trans (LinearEquiv.ofEq _ _ hk)
  have hs : (fun y : LinearMap.ker p => β y) = (fun y : LinearMap.ker p => γ y) := by
    funext y
    obtain ⟨c,rfl⟩ := e.surjective y
    exact sumNorm_right h hq c
  have ht := sumNorm_quotient h hq hk hA
  rw [← value_difference balls full h hβ (glue_ne hT.surjective hj hz)]
  unfold value
  rw [exact_value balls full h hb hT hj hz, exact_value balls full hβ ha ht hj hz,
    exact_value balls full (h.pullback u hu) ha hA hi hz, hs]
  simp only [Function.comp_apply]
  ring

theorem angle_change (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b) :
    volume w γ - volume w β = volume w b - volume w a := by
  have hi := wedge_ne (finBasis K (LinearMap.ker (p.comp u)))
  let e := (LinearEquiv.ofInjective v hv).trans (LinearEquiv.ofEq _ _ hk)
  have hj := wedge_ne (((finBasis K B).map e).reindex (finCongr e.finrank_eq))
  have hz := wedge_ne (finBasis K Z)
  rw [← angle balls full h hβ hq hu hv hk ha hb hA hT hi hj hz,
    ← value_difference balls full hb ha hz]
  unfold value
  rw [exact_value balls full h hb hT hj hz,
    exact_value balls full (h.pullback u hu) ha hA hi hz]
  simp only [Function.comp_apply]
  ring

end DetLine

theorem angle_eq_cell (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hv : Function.Injective v) (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b) :
    volume w γ - volume w β = volume w b - volume w a := by
  let i := (LinearMap.range u).subtype
  have hq' : IsQuotient (i.coprod v) (sumNorm γ i v) β := by
    intro x
    constructor
    · rintro ⟨⟨y,⟨c,rfl⟩⟩,d⟩ he
      exact (hq x).1 (c,d) he
    · obtain ⟨⟨c,d⟩,he,hc⟩ := (hq x).2
      exact ⟨(u.rangeRestrict c,d),he,hc⟩
  have hA' : IsQuotient (p.comp i) (γ ∘ i) a := by
    intro x
    constructor
    · rintro ⟨y,⟨c,rfl⟩⟩ he
      exact (hA x).1 c he
    · obtain ⟨c,he,hc⟩ := (hA x).2
      exact ⟨u.rangeRestrict c,he,hc⟩
  exact DetLine.angle_change balls full h hβ hq' (LinearMap.range u).subtype_injective hv hk
    ha hb hA' hT

theorem angle_nonnegative (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hv : Function.Injective v) (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b) :
    0 ≤ volume w b - volume w a := by
  rw [← angle_eq_cell balls full h hβ hq hv hk ha hb hA hT]
  exact sub_nonneg.mpr (volume_mono balls full h hβ (sumNorm_le h hq))


section Insertion
variable {D E Y : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
variable [AddCommGroup E] [Module K E]
variable [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- The pushed-down loss under a single insertion is at most the increase on the
distinguished order-switched cell, using the induced norms on all four spaces. -/
theorem insertion_le_cell (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hv : Function.Injective v) (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b)
    (i : D →ₗ[K] T) (hi : Function.Injective i)
    (f : E →ₗ[K] D) (R : D →ₗ[K] Y)
    (s : D → WithTop ℝ) (s' : E → WithTop ℝ)
    (hs : IsNorm w s) (hin : Gain 0 s γ i)
    (decompose : ∀ x z, (u.coprod v) z = i x → ∃ y, f y = x ∧ γ (v z.2) ≤ s' y)
    {old new : Y → WithTop ℝ} (ho : IsNorm w old) (hn : IsNorm w new)
    (hro : IsQuotient R s old) (hrn : IsQuotient (R.comp f) s' new) :
    volume w old - volume w new ≤ volume w b - volume w a := by
  rw [← angle_eq_cell balls full h hβ hq hv hk ha hb hA hT]
  exact volume_insert balls full γ β h hβ i hi f R s s' hs hin.at_zero
    (u.coprod v) (γ ∘ u) (γ ∘ v) hq (fun z => h.add _ _) decompose ho hn hro hrn

end Insertion


section Pullback

variable {D R : Type*} [AddCommGroup D] [Module K D] [AddCommGroup R] [Module K R]

/-- E is the pullback of the scalar line after applying q to the
P factor. Writing both coordinates avoids choosing a section of q. -/
def insertionSpace (π : T →ₗ[K] R) (i : D →ₗ[K] T) (v : B →ₗ[K] T) :
    Submodule K (D × B) :=
  LinearMap.ker ((π.comp i).coprod (-(π.comp v)))

def contract (π : T →ₗ[K] R) (i : D →ₗ[K] T) (v : B →ₗ[K] T) :
    insertionSpace π i v →ₗ[K] D :=
  (LinearMap.fst K D B).comp (insertionSpace π i v).subtype

def insertImage (π : T →ₗ[K] R) (i : D →ₗ[K] T) (v : B →ₗ[K] T) :
    insertionSpace π i v →ₗ[K] T :=
  v.comp ((LinearMap.snd K D B).comp (insertionSpace π i v).subtype)

omit balls full [FiniteDimensional K T] [FiniteDimensional K B] in
theorem insertionSpace_mem (π : T →ₗ[K] R) (i : D →ₗ[K] T) (v : B →ₗ[K] T) (z : D × B) :
    z ∈ insertionSpace π i v ↔ π (i z.1) = π (v z.2) := by
  rw [insertionSpace,LinearMap.mem_ker]
  change π (i z.1) + -π (v z.2) = 0 ↔ _
  rw [← sub_eq_add_neg,sub_eq_zero]

omit balls full [FiniteDimensional K T] [FiniteDimensional K B] in
theorem insertImage_injective (π : T →ₗ[K] R) (i : D →ₗ[K] T)
    (hi : Function.Injective (π.comp i)) (hv : Function.Injective v) :
    Function.Injective (insertImage π i v) := by
  intro x y hxy
  apply Subtype.ext
  have h2 : x.val.2 = y.val.2 := hv hxy
  refine Prod.ext ?_ h2
  apply hi
  change π (i x.val.1) = π (i y.val.1)
  rw [(insertionSpace_mem π i v _).mp x.property,h2,
      (insertionSpace_mem π i v _).mp y.property]

omit balls full [FiniteDimensional K T] [FiniteDimensional K B] in
theorem pullback_decomposition (π : T →ₗ[K] R) (i : D →ₗ[K] T)
    (hπ : ∀ x, π (u x) = 0) (x : D) (z : A × B)
    (hz : (u.coprod v) z = i x) :
    ∃ y, contract π i v y = x ∧ insertImage π i v y = v z.2 := by
  have he : (x,z.2) ∈ insertionSpace π i v := by
    rw [insertionSpace_mem]
    change π (i x) = π (v z.2)
    change u z.1 + v z.2 = i x at hz
    rw [← hz,map_add,hπ,zero_add]
  exact ⟨⟨(x,z.2),he⟩,rfl,rfl⟩

variable [FiniteDimensional K D]
variable {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- Applying the first-leg quotient gives the decomposition via the pullback description
of the next T-factor. -/
theorem pullback_le_cell (h : IsNorm w γ) (hβ : IsNorm w β)
    (hq : IsQuotient (u.coprod v) (sumNorm γ u v) β)
    (hv : Function.Injective v) (hk : LinearMap.range v = LinearMap.ker p)
    (ha : IsNorm w a) (hb : IsNorm w b)
    (hA : IsQuotient (p.comp u) (γ ∘ u) a) (hT : IsQuotient p γ b)
    (i : D →ₗ[K] T) (π : T →ₗ[K] R)
    (hi : Function.Injective (π.comp i)) (hπ : ∀ x, π (u x) = 0)
    (F : D →ₗ[K] Y) (s : D → WithTop ℝ) (hs : IsNorm w s) (hin : Gain 0 s γ i)
    {old new : Y → WithTop ℝ} (ho : IsNorm w old) (hn : IsNorm w new)
    (hro : IsQuotient F s old)
    (hrn : IsQuotient (F.comp (contract π i v)) (γ ∘ insertImage π i v) new) :
    volume w old - volume w new ≤ volume w b - volume w a := by
  have hinj : Function.Injective i := fun x y he => hi (congrArg π he)
  apply insertion_le_cell balls full h hβ hq hv hk ha hb hA hT i hinj
      (contract π i v) F _ _ hs hin _ ho hn hro hrn
  intro x z hz
  obtain ⟨y,hy,hv'⟩ := pullback_decomposition π i hπ x z hz
  exact ⟨y,hy,by rw [Function.comp_apply,hv']⟩

end Pullback

end LeanK6.Flag
