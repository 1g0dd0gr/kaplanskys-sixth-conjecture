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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Subcanonical
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleChart

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

variable {R : Sieve S} (h : R ∈ etaleTopology S)

include h

theorem yoneda_sheaf (U : Site) : Presieve.IsSheafFor (yoneda.obj U) R.arrows := by
  let : etaleTopology.Subcanonical := etale_subcanonical
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J:=etaleTopology) (yoneda.obj U)).isSheafFor _ (by rwa [Sieve.generate_sieve])

theorem unique_map (a b : S ⟶ U) (e : ∀ {T : Site} (f : T ⟶ S), R f → f ≫ a = f ≫ b) :
    a = b :=
  (yoneda_sheaf h U).isSeparatedFor.ext (t₁:=a) (t₂:=b) (fun _ f hf => e f hf)

theorem glue_map (a : ∀ {T : Site} (f : T ⟶ S), R f → (T ⟶ U))
    (e : ∀ {T V : Site} (f : T ⟶ S) (hf : R f) (g : V ⟶ T),
      g ≫ a f hf = a (g ≫ f) (R.downward_closed hf g)) :
    ∃ x : S ⟶ U, ∀ {T : Site} (f : T ⟶ S) (hf : R f), f ≫ x = a f hf := by
  let p : Presieve.FamilyOfElements (yoneda.obj U) R.arrows := fun _ f hf => a f hf
  have c : p.Compatible := by
    intro T T' V g g' f f' hf hf' eq
    change g ≫ a f hf = g' ≫ a f' hf'
    rw [e,e]
    exact (show ∀ {x y : V ⟶ S} (hx : R x) (hy : R y), x = y → a x hx = a y hy
      from by rintro _ _ _ _ rfl; rfl) _ _ eq
  exact ⟨(yoneda_sheaf h U).amalgamate p c,fun f hf => (yoneda_sheaf h U).valid_glue c f hf⟩

variable {K : Type} [CommRing K] [Algebra ℂ K]

theorem unique_algebra (a b : K →ₐ[ℂ] S.unop)
    (e : ∀ {T : Site} (f : T ⟶ S), R f → f.unop.hom.comp a = f.unop.hom.comp b) :
    a = b := by
  have w := unique_map h (CommAlgCat.ofHom a).op (CommAlgCat.ofHom b).op
    (fun f hf => Quiver.Hom.unop_inj (CommAlgCat.hom_ext (e f hf)))
  exact congrArg (fun q => q.unop.hom) w

theorem glue_algebra (a : ∀ {T : Site} (f : T ⟶ S), R f → (K →ₐ[ℂ] T.unop))
    (e : ∀ {T V : Site} (f : T ⟶ S) (hf : R f) (g : V ⟶ T),
      g.unop.hom.comp (a f hf) = a (g ≫ f) (R.downward_closed hf g)) :
    ∃ x : K →ₐ[ℂ] S.unop, ∀ {T : Site} (f : T ⟶ S) (hf : R f), f.unop.hom.comp x = a f hf := by
  obtain ⟨x,hx⟩ := glue_map (U:=op (CommAlgCat.of ℂ K)) h
    (fun f hf => (CommAlgCat.ofHom (a f hf)).op)
    (fun f hf g => Quiver.Hom.unop_inj (CommAlgCat.hom_ext (e f hf g)))
  exact ⟨x.unop.hom,fun f hf => congrArg (fun q => q.unop.hom) (hx f hf)⟩

end LeanK6.Divisibility.RootComparison.Etale
end
