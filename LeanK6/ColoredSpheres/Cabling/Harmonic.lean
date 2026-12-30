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
public import LeanK6.Rigidity.PeriodMaps.SumNaturality
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option autoImplicit false

/-!
§4.1. Canonical harmonic one-forms on smooth proper Kähler algebraic
Deligne–Mumford stacks, with coefficients in semisimple complex
local systems.

A stack is represented by the action of its fundamental group on the
universal cover. The canonical representative of a class is a closed
one-form with values in the local system. Its integrals between points of
the cover are expressed in the parallel trivialization. The structure
`Theory` records existence and compatibility with direct sums,
isomorphisms, and algebraic pullbacks.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic
open Cochain Canonical

/-- The points of a universal cover with the action of the fundamental group. -/
structure Cover where
  group : Type
  [grp : Group group]
  space : Type
  [act : MulAction group space]

attribute [instance] Cover.grp Cover.act

/-- A lift of a map to the universal covers. -/
structure Cover.Map (A B : Cover) where
  hom : A.group →* B.group
  map : A.space → B.space
  equiv : ∀ g x, map (g • x) = hom g • map x

def Cover.Map.comp {A B D : Cover} (g : Cover.Map B D) (f : Cover.Map A B) : Cover.Map A D where
  hom := g.hom.comp f.hom
  map x := g.map (f.map x)
  equiv a x := by rw [f.equiv,g.equiv]; rfl

def Cover.prod (A B : Cover) : Cover where
  group := A.group × B.group
  space := A.space × B.space
  act := {
    smul := fun g x => (g.1 • x.1,g.2 • x.2)
    one_smul := fun x => Prod.ext (one_smul _ _) (one_smul _ _)
    mul_smul := fun g h x => Prod.ext (mul_smul _ _ _) (mul_smul _ _ _) }

/-- The slice of a product through a point of the second factor. -/
def Cover.left (A B : Cover) (y : B.space) : Cover.Map A (A.prod B) where
  hom := MonoidHom.inl _ _
  map x := (x,y)
  equiv _ _ := Prod.ext rfl (one_smul _ _).symm

def Cover.right (A B : Cover) (x : A.space) : Cover.Map B (A.prod B) where
  hom := MonoidHom.inr _ _
  map y := (x,y)
  equiv _ _ := Prod.ext (one_smul _ _).symm rfl

section Semisimple
variable {K G H E D : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]

/-- Every stable subspace has a stable complement. -/
def Semisimple (ρ : G →* Module.End K E) : Prop :=
  ∀ W : Submodule K E, (∀ g x, x ∈ W → ρ g x ∈ W) →
    ∃ U : Submodule K E, IsCompl W U ∧ ∀ g x, x ∈ U → ρ g x ∈ U

theorem semisimple_split (p : Period K G E) : Semisimple p.T ↔ p.SplitAction := Iff.rfl

theorem Semisimple.onto {ρ : G →* Module.End K E} (h : Semisimple ρ) {f : H →* G}
    (hf : Function.Surjective f) : Semisimple (ρ.comp f) := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h W (fun g x hx => by
    obtain ⟨a,rfl⟩ := hf g
    exact hW a x hx)
  exact ⟨U,c,fun g x hx => hU _ x hx⟩

/-- A flat isomorphism carries complements to complements. -/
theorem Semisimple.transport {ρ : G →* Module.End K E} {σ : G →* Module.End K D}
    (h : Semisimple ρ) (e : E ≃ₗ[K] D) (he : ∀ g x, e (ρ g x) = σ g (e x)) : Semisimple σ := by
  intro W hW
  obtain ⟨U,c,hU⟩ := h (W.comap e.toLinearMap) (fun g x hx => by
    change e (ρ g x) ∈ W
    rw [he]; exact hW g _ hx)
  refine ⟨U.map e.toLinearMap,?_,?_⟩
  · have m := c.map (Submodule.orderIsoMapComap e)
    change IsCompl ((W.comap e.toLinearMap).map e.toLinearMap) (U.map e.toLinearMap) at m
    rwa [Submodule.map_comap_eq_of_surjective e.surjective] at m
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨ρ g x,hU g x hx,he g x⟩

theorem semisimple_scalar : Semisimple (1 : G →* Module.End K K) := by
  intro W _
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl W
  exact ⟨U,hU,fun _ _ hx => hx⟩

/-- The direct sum of two local systems. -/
def sumRep (ρ : G →* Module.End K E) (σ : G →* Module.End K D) :
    G →* Module.End K (E × D) where
  toFun g := (ρ g).prodMap (σ g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' g h := by rw [map_mul,map_mul]; rfl

theorem sumRep_apply (ρ : G →* Module.End K E) (σ : G →* Module.End K D) (g : G) (x : E × D) :
    sumRep ρ σ g x = (ρ g x.1,σ g x.2) := rfl

theorem Semisimple.sum {ρ : G →* Module.End K E} {σ : G →* Module.End K D}
    (hρ : Semisimple ρ) (hσ : Semisimple σ) : Semisimple (sumRep ρ σ) := by
  intro W hW
  obtain ⟨U₁,c₁,h₁⟩ := hσ (W.comap (LinearMap.inr K E D)) (fun g x hx => by
    have h := hW g _ hx
    change (0,σ g x) ∈ W
    change (ρ g 0,σ g x) ∈ W at h
    rwa [map_zero] at h)
  obtain ⟨U₂,c₂,h₂⟩ := hρ (W.map (LinearMap.fst K E D)) (fun g x hx => by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨sumRep ρ σ g y,hW g y hy,rfl⟩)
  refine ⟨U₂.prod U₁,⟨?_,?_⟩,fun g x hx => ⟨h₂ g _ hx.1,h₁ g _ hx.2⟩⟩
  · rw [Submodule.disjoint_def]
    rintro ⟨e,d⟩ hw ⟨he,hd⟩
    have e0 : e = 0 := Submodule.disjoint_def.mp c₂.disjoint e ⟨_,hw,rfl⟩ he
    subst e0
    have d0 : d = 0 := Submodule.disjoint_def.mp c₁.disjoint d hw hd
    subst d0
    rfl
  · rw [codisjoint_iff,eq_top_iff]
    rintro ⟨e,d⟩ _
    obtain ⟨_,⟨⟨w,v⟩,hw,rfl⟩,u,hu,eq⟩ := Submodule.mem_sup.mp
      (c₂.sup_eq_top.symm ▸ Submodule.mem_top : e ∈ W.map (LinearMap.fst K E D) ⊔ U₂)
    obtain ⟨a,ha,b,hb,eq'⟩ := Submodule.mem_sup.mp
      (c₁.sup_eq_top.symm ▸ Submodule.mem_top : d-v ∈ W.comap (LinearMap.inr K E D) ⊔ U₁)
    refine Submodule.mem_sup.mpr ⟨(w,v)+(0,a),W.add_mem hw ha,(u,b),⟨hu,hb⟩,?_⟩
    refine Prod.ext ?_ ?_
    · change w+0+u = e
      rw [add_zero]; exact eq
    · change v+a+b = d
      rw [add_assoc,eq',add_sub_cancel]

/-- The class of a pair of cocycles. -/
def pairZ {ρ : G →* Module.End K E} {σ : G →* Module.End K D} (a : Z ρ) (b : Z σ) :
    Z (sumRep ρ σ) :=
  ⟨fun g => (a.val g,b.val g),fun g h => Prod.ext (a.property g h) (b.property g h)⟩
end Semisimple

/-- Canonical harmonic one-forms. `Str A` is the type
of smooth proper Kähler algebraic Deligne–Mumford stacks whose universal
cover is `A`, and `Alg` is the set of lifts of algebraic maps. The value
`form s ρ c x y` is the integral from `y` to `x` of the canonical
representative of the class `c`. -/
structure Theory where
  Str : Cover → Type 1
  Alg : ∀ {A B : Cover}, Str A → Str B → Cover.Map A B → Prop
  comp : ∀ {A B D : Cover} {s : Str A} {t : Str B} {u : Str D} {f : Cover.Map A B}
    {g : Cover.Map B D}, Alg s t f → Alg t u g → Alg s u (g.comp f)
  prod : ∀ {A B : Cover}, Str A → Str B → Str (A.prod B)
  alg_left : ∀ {A B : Cover} (s : Str A) (t : Str B) (y : B.space),
    Alg s (prod s t) (A.left B y)
  alg_right : ∀ {A B : Cover} (s : Str A) (t : Str B) (x : A.space),
    Alg t (prod s t) (A.right B x)
  form : ∀ {A : Cover} (_ : Str A) {E : Type} [AddCommGroup E] [Module ℂ E]
    (ρ : A.group →* Module.End ℂ E), H1 ρ →ₗ[ℂ] A.space → A.space → E
  /-- The integrals of the representative of the class of a cocycle have
  a primitive which transforms by the affine action of the cocycle. -/
  deck : ∀ {A : Cover} (s : Str A) {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (ρ : A.group →* Module.End ℂ E), Semisimple ρ → ∀ z : Z ρ,
    ∃ F : A.space → E, (∀ x y, F x - F y = form s ρ (Submodule.Quotient.mk z) x y) ∧
      ∀ g x, F (g • x) = (rep ρ z).act g (F x)
  /-- Compatibility with direct sums. -/
  sum : ∀ {A : Cover} (s : Str A) {E D : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (ρ : A.group →* Module.End ℂ E) (σ : A.group →* Module.End ℂ D),
    Semisimple ρ → Semisimple σ → ∀ (a : Z ρ) (b : Z σ) x y,
    form s (sumRep ρ σ) (Submodule.Quotient.mk (pairZ a b)) x y =
      (form s ρ (Submodule.Quotient.mk a) x y,form s σ (Submodule.Quotient.mk b) x y)
  /-- Compatibility with isomorphisms of local systems. -/
  iso : ∀ {A : Cover} (s : Str A) {E D : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
    (ρ : A.group →* Module.End ℂ E) (σ : A.group →* Module.End ℂ D) (e : E ≃ₗ[ℂ] D)
    (he : ∀ g x, e.toLinearMap (ρ g x) = σ g (e.toLinearMap x)), Semisimple ρ →
    ∀ (c : H1 ρ) x y, form s σ (mapH ρ σ e.toLinearMap he c) x y = e (form s ρ c x y)
  /-- The pullback along an algebraic map remains semisimple. -/
  semisimple : ∀ {A B : Cover} {s : Str A} {t : Str B} {f : Cover.Map A B}, Alg s t f →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : B.group →* Module.End ℂ E), Semisimple ρ → Semisimple (ρ.comp f.hom)
  /-- Compatibility with the pullback along an algebraic map. -/
  pull : ∀ {A B : Cover} {s : Str A} {t : Str B} {f : Cover.Map A B}, Alg s t f →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : B.group →* Module.End ℂ E), Semisimple ρ → ∀ (c : H1 ρ) x y,
    form s (ρ.comp f.hom) (restrict ρ f.hom c) x y = form t ρ c (f.map x) (f.map y)

namespace Theory
variable (h : Theory) {A B : Cover} (s : h.Str A) (t : h.Str B)
  {E D : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

theorem form_sub (ρ : A.group →* Module.End ℂ E) (hρ : Semisimple ρ) (c : H1 ρ) (x y z : A.space) :
    h.form s ρ c x z - h.form s ρ c y z = h.form s ρ c x y := by
  obtain ⟨z₁,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨F,hF,-⟩ := h.deck s ρ hρ z₁
  rw [← hF,← hF,← hF,sub_sub_sub_cancel_right]

/-- A class with vanishing canonical representative is zero. -/
theorem form_injective (ρ : A.group →* Module.End ℂ E) (hρ : Semisimple ρ) [Nonempty A.space]
    (c : H1 ρ) (hc : ∀ x y, h.form s ρ c x y = 0) : c = 0 := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨F,hF,dF⟩ := h.deck s ρ hρ z
  obtain ⟨x⟩ := ‹Nonempty A.space›
  refine (class_zero (rep ρ z)).mpr ((Period.principal_iff _).mpr ⟨F x,fun g => ?_⟩)
  rw [← dF]
  exact sub_eq_zero.mp ((hF _ _).trans (hc _ _))

variable {X H : Type} [Group H] (f : A.group →* H) (γ : X → A.space) (x₀ : A.space)

/-- The primitive along a family of points of the cover, normalized at
one point, for representations of a group receiving the fundamental group. -/
def lift (ρ : H →* Module.End ℂ E) : H1 ρ →ₗ[ℂ] X → E where
  toFun c t := h.form s (ρ.comp f) (restrict ρ f c) (γ t) x₀
  map_add' a b := by funext t; rw [map_add,map_add]; rfl
  map_smul' a b := by funext t; rw [map_smul,map_smul]; rfl

theorem lift_sub (ρ : H →* Module.End ℂ E) (hρ : Semisimple (ρ.comp f)) (c : H1 ρ) (a b : X) :
    h.lift s f γ x₀ ρ c a - h.lift s f γ x₀ ρ c b =
      h.form s (ρ.comp f) (restrict ρ f c) (γ a) (γ b) :=
  h.form_sub s _ hρ _ _ _ _

/-- Naturality for direct sums and their flat automorphisms. -/
theorem lift_natural (ρ : H →* Module.End ℂ E) (σ : H →* Module.End ℂ D)
    (hρ : Semisimple (ρ.comp f)) (hσ : Semisimple (σ.comp f)) :
    SumNatural (h.lift s f γ x₀ ρ) (h.lift s f γ x₀ σ) := by
  intro F hF a b c d hc t
  let ρ' := ρ.comp f
  let σ' := σ.comp f
  have flat : ∀ g x, F.toLinearMap (sumRep ρ' σ' g x) = sumRep ρ' σ' g (F.toLinearMap x) :=
    fun g x => hF (f g) x
  have e := h.iso s (sumRep ρ' σ') (sumRep ρ' σ') F flat (hρ.sum hσ)
    (Submodule.Quotient.mk (pairZ (resZ ρ f a) (resZ σ f b))) (γ t) x₀
  have cl : mapH (sumRep ρ' σ') (sumRep ρ' σ') F.toLinearMap flat
      (Submodule.Quotient.mk (pairZ (resZ ρ f a) (resZ σ f b))) =
      Submodule.Quotient.mk (pairZ (resZ ρ f c) (resZ σ f d)) :=
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun g => (hc (f g)).symm))
  rw [cl,h.sum s ρ' σ' hρ hσ,h.sum s ρ' σ' hρ hσ] at e
  exact e

/-- The pullback of a class by an algebraic map, read along a path. -/
theorem lift_pull {L : Type} [Group L] {A' : Cover} {s' : h.Str A'} (f' : A'.group →* L)
    {Y : Type} (γ' : Y → A'.space) (y₀ : A'.space)
    (π : H →* L) (m : Cover.Map A A') (hm : h.Alg s s' m) (hom : f'.comp m.hom = π.comp f)
    (τ : L →* Module.End ℂ E) (hτ : Semisimple (τ.comp f')) (c : H1 τ)
    {a b : X} {a' b' : Y} (ha : m.map (γ a) = γ' a') (hb : m.map (γ b) = γ' b') :
    h.lift s f γ x₀ (τ.comp π) (restrict τ π c) a - h.lift s f γ x₀ (τ.comp π) (restrict τ π c) b =
      h.lift s' f' γ' y₀ τ c a' - h.lift s' f' γ' y₀ τ c b' := by
  have hs := h.semisimple hm (τ.comp f') hτ
  have key : ∀ (q : A.group →* L), q = f'.comp m.hom →
      ∀ x y, h.form s (τ.comp q) (restrict τ q c) x y =
        h.form s' (τ.comp f') (restrict τ f' c) (m.map x) (m.map y) := by
    rintro q rfl x y
    rw [← h.pull hm (τ.comp f') hτ]
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  have ss : Semisimple ((τ.comp π).comp f) := by
    have : (τ.comp π).comp f = (τ.comp f').comp m.hom := by
      rw [MonoidHom.comp_assoc,← hom]; rfl
    rw [this]; exact hs
  rw [lift_sub h s f γ x₀ (τ.comp π) ss,lift_sub h s' f' γ' y₀ τ hτ,← ha,← hb,
    ← key (π.comp f) hom.symm]
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

end Theory

end LeanK6.PeriodMaps.Harmonic
end
