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

public import LeanK6.Rigidity.ResolutionOfPairs.GlueByGeneric
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveAtlas
public import LeanK6.Rigidity.ResolutionOfPairs.ProjectiveGraph

@[expose] public section

/-!
# Projectivity of the resolved compactification

The normalized-coordinate atlas identifies the resolved scheme with the
integral closed image of its generic point in projective space. The chart
rings and the common dominant point on both sides are the same.
-/

noncomputable section
namespace ResolutionCharts.ProjectiveAtlas

open AlgebraicGeometry CategoryTheory MvPolynomial ProjectiveImage

variable {k K A I : Type} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
    {Z : Scheme.{0}} {q : A →ₐ[k] K} {F : I → A} {a : I → MvPolynomial I k}
    {π : Z ⟶ Spec (CommRingCat.of k)} [IsSeparated π] {j : Spec (CommRingCat.of A) ⟶ Z}
    {E : Z.IdealSheafData} (C : ProjectiveAtlas q F a π j E)

include C

set_option backward.isDefEq.respectTransparency false in
theorem iso_projective_image (M : Model k (fun i => q (F i)))
    (cover : ∀ y : M.space, ∃ i : I, q (F i) ≠ 0 ∧ y ∈ (M.charts.U i).val) :
    ∃ f : Z ≅ M.space, f.hom ≫ M.base = π := by
  let J := {i // q (F i) ≠ 0}
  let B (i : J) := Spec (CommRingCat.of (graphRing k F i.val))
  let p (i : J) : Spec (CommRingCat.of K) ⟶ B i :=
    Spec.map (CommRingCat.ofHom (C.ξ i.val i.property))
  let u (i : J) : B i ⟶ Z := C.ι i.val i.property
  have : ∀ i, IsReduced (B i) := by
    intro i
    have : IsReduced (graphRing k F i.val) :=
      isReduced_of_injective (C.ξ i.val i.property) (C.inj i.val i.property)
    dsimp [B]
    infer_instance
  have : ∀ i, IsDominant (p i) := by
    intro i
    let ξ := C.ξ i.val i.property
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ξ).mpr ?_⟩
    rw [(RingHom.injective_iff_ker_eq_bot ξ).mp (C.inj i.val i.property)]
    exact bot_le
  have : ∀ i, IsOpenImmersion (u i) := fun i => C.immersion i.val i.property
  have he := fun i : J => standard_chart_of_quotient M i.val i.property _
    (C.ξ i.val i.property) (C.inj i.val i.property) (C.eval i.val i.property)
  choose v hv hb hr hg using he
  have : IsProper M.base := M.proper
  have hU (z : Z) : ∃ i : J, z ∈ Set.range (u i) := by
    obtain ⟨i,hi,hz⟩ := C.cover z
    exact ⟨⟨i,hi⟩,hz⟩
  have hV (y : M.space) : ∃ i : J, y ∈ Set.range (v i) := by
    obtain ⟨i,hi,hy⟩ := cover y
    exact ⟨⟨i,hi⟩,by rw [hr]; exact hy⟩
  obtain ⟨f,hf,_⟩ := iso_by_dominant π M.base B p u v hU hV
    (fun i => (C.base i.val i.property).trans (hb i).symm)
    (fun i l => (C.generic i.val i.property).trans (C.generic l.val l.property).symm)
    (fun i l => (hg i).trans (hg l).symm)
  exact ⟨f,hf⟩

theorem projective [Finite I] : HasProjectiveEmbedding π := by
  let t : PrimeSpectrum K := ⟨⊥,inferInstance⟩
  obtain ⟨i,hi,_⟩ := C.cover ((Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j) t)
  obtain ⟨M,⟨J,hJ,e,he,hπ⟩,hcov⟩ := projective_model k (fun l => q (F l)) hi
  obtain ⟨f,hf⟩ := C.iso_projective_image M hcov
  refine ⟨J,hJ,f.hom ≫ e,inferInstance,?_⟩
  rw [Category.assoc,hπ,hf]

end ResolutionCharts.ProjectiveAtlas
end
