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

public import LeanK6.Moduli.UniversalCurve.Fibers.FieldUnique
public import LeanK6.Moduli.UniversalCurve.StableFamilies.OrdinaryModuli

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open LocalModels

variable {A B D : SchemeOver} {m : ℕ} {hm : 2 ≤ m}
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}

theorem LocalModels.one (v : D ⟶ B) [Flat v.left] [Surjective v.left] [QuasiCompact v.left]
    (c : Nonempty (Chart hm p s v)) : Covered hm p s := by
  apply family (I:=PUnit.{1}) (U:=fun _ => D) (fun _ => v) _ (fun _ => c)
  rw [LocalModels.topology, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
    Sieve.ofArrows]
  apply Precoverage.generate_mem_toGrothendieck
  exact (Presieve.ofArrows_pUnit v.left).symm ▸ v.left.singleton_mem_fpqcPrecoverage

variable (H : StableFamily hm p s)
variable {K : Type} [Field K] [Algebra ℂ K]

theorem StableFamily.mark_injective (t : space (spec K) ⟶ B) :
    Function.Injective (Change.mark H.sections t) := by
  intro i j e
  by_contra h
  have l := H.separate i j h
  rw [Set.disjoint_left] at l
  have g : t ≫ s i = t ≫ s j := by rw [← Change.mark_total H.sections,
    ← Change.mark_total H.sections,e]
  let z : (space (spec K)).left := IsLocalRing.closedPoint K
  exact l (Set.mem_range_self (t.left z)) ⟨t.left z,
    congrArg (fun a : space (spec K) ⟶ A => a.left z) g.symm⟩

include H in
theorem StableFamily.geometric_chart [IsAlgClosed K] (t : space (spec K) ⟶ B) :
    Nonempty (Chart hm p s t) := by
  obtain ⟨G⟩ := H.fibers K t
  obtain ⟨⟨x,f⟩,⟨u,k⟩,_⟩ := G.model_unique (H.mark_injective t)
  exact ⟨{
    Y := Change.source p t
    q := Change.toBase p t
    a := Change.original p t
    cart := (IsPullback.of_hasPullback p t).flip
    mark := Change.mark H.sections t
    sec := Change.mark_base H.sections t
    label := Change.mark_total H.sections t
    base := x, total := f, model := u, marked := k }⟩

variable {q : A ⟶ space (spec K)} {z : Option (Fin m) → (space (spec K) ⟶ A)}

theorem stable_iff_covered :
    StableFamily hm q z ↔ Covered hm q z := by
  refine ⟨fun h => ?_,fun c => c.stable (projection_unique hm)⟩
  let L := AlgebraicClosure K
  let := ((algebraMap K L).comp (algebraMap ℂ K)).toAlgebra
  let g : K →ₐ[ℂ] L := { __ := algebraMap K L, commutes' := fun _ => rfl }
  let t := send (show spec L ⟶ spec K from (CommAlgCat.ofHom g).op)
  have flat : Flat t.left := inferInstanceAs (Flat (show Spec (CommRingCat.of L) ⟶
    Spec (CommRingCat.of K) from t.left))
  have surj : Surjective t.left :=
    ⟨fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim (α:=PrimeSpectrum K) _ _⟩⟩
  have qc : QuasiCompact t.left :=
    inferInstanceAs (QuasiCompact (show Spec (CommRingCat.of L) ⟶
      Spec (CommRingCat.of K) from t.left))
  exact LocalModels.one t (h.geometric_chart t)



section

variable {p : A ⟶ space (spec K)} {s : Option (Fin m) → (space (spec K) ⟶ A)}

theorem StableFamily.field_model_unique (H : StableFamily hm p s) :
    ∃! z : (space (spec K) ⟶ M m) × (A ⟶ C m),
      IsPullback p z.2 z.1 (Models.projection hm) ∧
      ∀ i, s i ≫ z.2 = z.1 ≫ Models.marking hm i := by
  exact (stable_iff_covered.mp H).classify (projection_unique hm)

theorem stable_iff_sections_model :
    StableFamily hm p s ↔ (∀ i, s i ≫ p = 𝟙 _) ∧
      ∃! z : (space (spec K) ⟶ M m) × (A ⟶ C m),
        IsPullback p z.2 z.1 (Models.projection hm) ∧
        ∀ i, s i ≫ z.2 = z.1 ≫ Models.marking hm i := by
  constructor
  · exact fun H => ⟨H.sections,H.field_model_unique⟩
  rintro ⟨sec,z,⟨u,k⟩,_⟩
  exact StableFamily.of_cartesian hm sec z.1 z.2 u k

theorem stable_iff_model_unique (sec : ∀ i, s i ≫ p = 𝟙 _) :
    StableFamily hm p s ↔ ∃! z : (space (spec K) ⟶ M m) × (A ⟶ C m),
      IsPullback p z.2 z.1 (Models.projection hm) ∧
      ∀ i, s i ≫ z.2 = z.1 ≫ Models.marking hm i := by
  rw [stable_iff_sections_model,and_iff_right sec]

end

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
