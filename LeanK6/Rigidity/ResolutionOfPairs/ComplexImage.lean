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

public import LeanK6.Rigidity.ResolutionOfPairs.AffineCharts
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.Projective
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.StrictClosure

@[expose] public section

/-!
# The complex topology on the projective image

The compactification uses the ordinary complex topology on projectors. In
each pivot chart its normalized coordinates give the entire algebraic zero
locus. This uses two facts. On the distinguished principal open one
recovers exactly the affine characters. Saturation by its defining
coordinate leaves the chart ideal unchanged.
-/

noncomputable section
namespace ResolutionCharts

open LeanK6.ProjectiveChart LeanK6.SphereResolution MvPolynomial

variable {A I B : Type} [CommRing A] [Algebra ℂ A] [Fintype I] [Fintype B]
  {P : Type*} [TopologicalSpace P]
  (ρ : P → (A →ₐ[ℂ] ℂ)) (hρ : Function.Surjective ρ)

include hρ in
theorem normalized_range (a : I → A) (F : C(P,{v : I → ℂ // v ≠ 0}))
    (hF : ∀ u i, ρ u (a i) = (F u).val i) (k : I) :
    patchImage k (Set.range (pi.comp F)) =
      {x | ∃ χ : A →ₐ[ℂ] ℂ, χ (a k) ≠ 0 ∧ x = normalized a k χ} := by
  have formula (u : P) (hu : (F u).val k ≠ 0) :
      patchRead k (pi (F u)) = normalized a k (ρ u) := by
    rw [patchRead_pi k (F u) hu]
    funext i
    exact congrArg₂ (· / ·) (hF u i).symm (hF u k).symm
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,hu,rfl⟩
    have hne := (pi_pivot_ne_iff k (F u)).mp hu
    exact ⟨ρ u,(hF u k).trans_ne hne,formula u hne⟩
  · rintro ⟨χ,hχ,rfl⟩
    obtain ⟨u,rfl⟩ := hρ χ
    have hne := (hF u k).symm.trans_ne hχ
    exact ⟨_,⟨u,rfl⟩,pi_pivot_ne k (F u) hne,formula u hne⟩

include hρ in
theorem projective_chart_zeroLocus [Algebra.FiniteType ℂ A]
    (f : I → A) (g : B → A) (o : I) (ho : f o = 1)
    (hf : Algebra.adjoin ℂ (Set.range f) = ⊤)
    (hg : Ideal.span (Set.range g) = ⊤)
    (F : C(P,{v : I × B → ℂ // v ≠ 0}))
    (hF : ∀ u i, ρ u (productFamily f g i) = (F u).val i)
    (k : I × B) :
    patchImage k (projectiveClosure F) =
      zeroLocus ℂ (chartIdeal ℂ (productFamily f g) k) := by
  change patchImage k (closure (Set.range (pi.comp F))) = _
  have hsub : Set.range (pi.comp F) ⊆ Set.range pi := by
    rintro _ ⟨u,rfl⟩
    exact ⟨F u,rfl⟩
  rw [patchImage_closure k _ hsub, normalized_range ρ hρ _ F hF k]
  rcases k with ⟨i,j⟩
  rw [← chart_interior (k := ℂ) f g o i j ho hf hg]
  let J := chartIdeal ℂ (productFamily f g) (i,j)
  let t : MvPolynomial (I × B) ℂ := X (o,j)
  have hsat : strictIdeal J t = J := by
    ext p
    rw [strictIdeal_mem]
    constructor
    · rintro ⟨n,hp⟩
      exact chartIdeal_cancel_power (k := ℂ) f g o i j ho (n := n) hp
    · exact fun hp => ⟨0, by simpa using hp⟩
  have he := strict_exact J t
  rw [hsat] at he
  simpa only [t, eval_X] using he

end ResolutionCharts
end
