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

public import LeanK6.TensorNorms.Filtrations.Profiles

@[expose] public section

/-!
# The measured change of order from a single ambient square

Let A and B be the two subspaces of W, and p : W → J the quotient by B. Suppose p(A)
is given by an injection j : Z → J and the map A → Z is q. Restricting to A and then
quotienting by A ∩ B gives the norm a on Z. Quotienting by B and then restricting to Z
gives a second norm b. The intermediate sum T carries the two corresponding norms.
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal

variable {K : Type*} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {A B W Z J : Type} [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W]
variable [AddCommGroup Z] [Module K Z] [AddCommGroup J] [Module K J]

/-- The data of the square. For a tensor cut, i and k are the two
inclusions, p kills the k-direction, and q kills that same direction
inside A. -/
structure Square (i : A →ₗ[K] W) (k : B →ₗ[K] W)
    (p : W →ₗ[K] J) (j : Z →ₗ[K] J) (q : A →ₗ[K] Z) : Prop where
  hi : Function.Injective i
  hk : Function.Injective k
  hj : Function.Injective j
  exact : LinearMap.range k = LinearMap.ker p
  square : ∀ x, p (i x) = j (q x)

namespace Square
variable {i : A →ₗ[K] W} {k : B →ₗ[K] W}
    {p : W →ₗ[K] J} {j : Z →ₗ[K] J} {q : A →ₗ[K] Z}

abbrev whole (p : W →ₗ[K] J) (j : Z →ₗ[K] J) :=
  insertionSpace LinearMap.id j p

abbrev toZ (p : W →ₗ[K] J) (j : Z →ₗ[K] J) : whole p j →ₗ[K] Z :=
  contract LinearMap.id j p

abbrev toW (p : W →ₗ[K] J) (j : Z →ₗ[K] J) : whole p j →ₗ[K] W :=
  (LinearMap.snd K Z W).comp (whole p j).subtype

variable (D : Square i k p j q)
include D

theorem killed (x : B) : p (k x) = 0 := by
  exact LinearMap.mem_ker.mp (D.exact ▸ LinearMap.mem_range_self k x)

def left : A →ₗ[K] whole p j :=
  (q.prod i).codRestrict _ (fun x => (insertionSpace_mem LinearMap.id j p _).mpr (D.square x).symm)

def right : B →ₗ[K] whole p j :=
  ((0 : B →ₗ[K] Z).prod k).codRestrict _
    (fun x => (insertionSpace_mem LinearMap.id j p _).mpr ((map_zero j).trans (D.killed x).symm))

theorem w_inj : Function.Injective (toW p j) := by
  intro x y e
  apply Subtype.ext
  refine Prod.ext (D.hj ?_) e
  have he : x.val.2 = y.val.2 := e
  have hx : j x.val.1 = p x.val.2 :=
    (insertionSpace_mem LinearMap.id j p _).mp x.property
  have hy : j y.val.1 = p y.val.2 :=
    (insertionSpace_mem LinearMap.id j p _).mp y.property
  rw [hx,hy,he]

theorem left_inj : Function.Injective D.left :=
  fun _ _ h => D.hi (congrArg (toW p j) h)

theorem right_inj : Function.Injective D.right :=
  fun _ _ h => D.hk (congrArg (toW p j) h)

theorem exact_sum : LinearMap.range D.right = LinearMap.ker (toZ p j) := by
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    have hz : j (toZ p j x) = p (toW p j x) :=
      (insertionSpace_mem LinearMap.id j p _).mp x.property
    rw [hx,map_zero] at hz
    obtain ⟨y,hy⟩ := (show toW p j x ∈ LinearMap.range k by
      rw [D.exact,LinearMap.mem_ker]
      exact hz.symm)
    exact ⟨y,D.w_inj hy⟩

theorem sum_surjective (hq : Function.Surjective q) :
    Function.Surjective (D.left.coprod D.right) := by
  intro x
  obtain ⟨a,ha⟩ := hq (toZ p j x)
  obtain ⟨b,hb⟩ := (show x-D.left a ∈ LinearMap.range D.right by
    rw [D.exact_sum,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact ha.symm)
  exact ⟨(a,b),show D.left a + D.right b = x by rw [hb,add_sub_cancel]⟩

variable {s : W → WithTop ℝ} {r : J → WithTop ℝ} {a : Z → WithTop ℝ}

omit D in
theorem quotient (hp : IsQuotient p s r) :
    IsQuotient (toZ p j) (s ∘ toW p j) (r ∘ j) := by
  intro z
  constructor
  · intro x hx
    have hz : j (toZ p j x) = p (toW p j x) :=
      (insertionSpace_mem LinearMap.id j p _).mp x.property
    rw [hx] at hz
    exact (hp _).1 _ hz.symm
  · obtain ⟨x,hx,hv⟩ := (hp (j z)).2
    exact ⟨⟨(z,x),(insertionSpace_mem LinearMap.id j p _).mpr hx.symm⟩,rfl,hv⟩

variable [FiniteDimensional K A] [FiniteDimensional K B]
variable [FiniteDimensional K W] [FiniteDimensional K Z]
variable {Y V R : Type} [AddCommGroup Y] [Module K Y]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup R] [Module K R]

/-- A local coevaluation h with the given ambient gain takes values in the image of j
after the first quotient p. -/
theorem cell (balls : ScalarBalls w) (full : Function.Surjective w)
    (hs : IsNorm w s) (hr : IsNorm w r) (hp : IsQuotient p s r)
    (hq : IsQuotient q (s ∘ i) a)
    (h : V →ₗ[K] W) (z : V →ₗ[K] Z) (hz : ∀ x, p (h x) = j (z x))
    (π : W →ₗ[K] R) (hi : Function.Injective (π.comp h))
    (hπ : ∀ x, π (i x) = 0)
    {d : V → WithTop ℝ} (hd : IsNorm w d) (hin : Gain 0 d s h)
    (F : V →ₗ[K] Y) {old new : Y → WithTop ℝ}
    (ho : IsQuotient F d old)
    (hn : IsQuotient (F.comp (contract π h k)) (s ∘ insertImage π h k) new) :
    IsCell w old new (volume w (r ∘ j) - volume w a) := by
  let l : V →ₗ[K] whole p j := (z.prod h).codRestrict _
    (fun x => (insertionSpace_mem LinearMap.id j p _).mpr (hz x).symm)
  let γ := s ∘ toW p j
  have hg : IsNorm w γ := hs.pullback _ D.w_inj
  have hm : IsNorm w (sumNorm γ D.left D.right) :=
    prod_norm (hg.pullback _ D.left_inj) (hg.pullback _ D.right_inj)
  obtain ⟨β,hβ,hqβ⟩ := hm.quotient balls full _ (D.sum_surjective hq.surjective)
  have ha := hq.norm (hs.pullback i D.hi) balls full
  exact .byPullback hg hβ hqβ D.right_inj D.exact_sum ha (hr.pullback j D.hj)
    hq (quotient (j := j) hp) l (π.comp (toW p j)) hi hπ F d hd hin ho hn

end Square
end LeanK6.Flag
