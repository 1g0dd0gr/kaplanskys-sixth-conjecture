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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRealize
public import LeanK6.Moduli.RootStacks.Equations.Homeomorphism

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

open Topology Set RootAlgebra
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

def fiberwise {I : Type} {X Y : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ (Σ i, Y i) where
  toEquiv := Equiv.sigmaCongrRight (fun i => (e i).toEquiv)
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

abbrev AffineArrows (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  Σ i : TreeIndex m, Σ j : TreeIndex m, (arrowChart (tree i) (tree j) r).C

abbrev Graphs (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  Σ i : TreeIndex m, Σ j : TreeIndex m, ArrowGraph (tree i) (tree j) r

def chartArrows (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    AffineArrows m r ≃ₜ Graphs m r :=
  fiberwise fun i => fiberwise fun j => arrowComplex (tree i) (tree j) r

abbrev Ambient (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  FiniteNormal m r × FiniteNormal m r × RootSpace.Arrows m r

def coordinates (z : Graphs m r) : Ambient m r :=
  (⟨z.1,z.2.2.val.1⟩,⟨z.2.1,z.2.2.val.2.1⟩,z.2.2.val.2.2)

theorem in_sum {I : Type} {X : I → Type} (i j : I) (x : X j) :
    Sigma.mk j x ∈ Set.range (Sigma.mk (β:=X) i) ↔ j = i := by
  constructor
  · rintro ⟨y, e⟩
    exact congrArg Sigma.fst e.symm
  rintro rfl
  exact ⟨x,rfl⟩

theorem coordinates_inducing : IsInducing (coordinates (m:=m) (r:=r)) := by
  refine inducing_sigma.mpr ⟨fun i => ?_,fun i => ?_⟩
  · refine inducing_sigma.mpr ⟨fun j => ?_,fun j => ?_⟩
    · have ind (i : TreeIndex m) : IsInducing (Sigma.mk (β:=fun i => (chart (tree i) r).C) i) :=
        IsEmbedding.sigmaMk.isInducing
      exact ((ind i).prodMap ((ind j).prodMap (IsInducing.id (X:=RootSpace.Arrows m r)))).comp
        (IsInducing.subtypeVal (t:={z : (chart (tree i) r).C × (chart (tree j) r).C × RootSpace.Arrows m r |
          z.2.2.src = interpret (tree i) r z.1 ∧
          z.2.2.tgt = interpret (tree j) r z.2.1}))
    · exact ⟨(fun z : Ambient m r => z.2.1) ⁻¹' Set.range (Sigma.mk j),
        isOpen_range_sigmaMk.preimage continuous_snd.fst,
        fun x => in_sum (X:=fun l : TreeIndex m => (chart (tree l) r).C) j x.1 x.2.val.2.1⟩
  · exact ⟨(fun z : Ambient m r => z.1) ⁻¹' Set.range (Sigma.mk i),
      isOpen_range_sigmaMk.preimage continuous_fst,
      fun x => in_sum (X:=fun l : TreeIndex m => (chart (tree l) r).C) i x.1 x.2.2.val.1⟩

abbrev AllArrows (f : C(FiniteNormal m r,Moduli.RootCurve m r)) :=
  Orbifold.Arrow (Reindex.Point (RootSpace.atlas m r) f)

def forgetCoordinates (f : C(FiniteNormal m r,Moduli.RootCurve m r))
    (p : AllArrows f) : Ambient m r :=
  (p.src.val,p.tgt.val,pack ((Reindex.forget (RootSpace.atlas m r) f).map p.hom))

theorem forget_inducing (f : C(FiniteNormal m r,Moduli.RootCurve m r)) :
    IsInducing (forgetCoordinates f) :=
  let k := (Reindex.homeo (RootSpace.atlas m r) f).isInducing
  (k.prodMap (k.prodMap (IsInducing.id (X:=RootSpace.Arrows m r)))).comp (IsInducing.induced (Reindex.coords (RootSpace.atlas m r) f))

def decodeArrow (z : Graphs m r) : AllArrows (finiteBase m r) :=
  ⟨⟨(coordinates z).1⟩,⟨(coordinates z).2.1⟩,
    (show (finiteBase m r (coordinates z).1 ⟶ finiteBase m r (coordinates z).2.1) from
      eqToHom z.2.2.property.1.symm ≫ z.2.2.val.2.2.hom ≫ eqToHom z.2.2.property.2)⟩

def encodeArrow (p : AllArrows (finiteBase m r)) : Graphs m r :=
  ⟨p.src.val.1,p.tgt.val.1,⟨(p.src.val.2,p.tgt.val.2,(forgetCoordinates _ p).2.2),rfl,rfl⟩⟩

theorem decode_coordinates (z : Graphs m r) :
    forgetCoordinates (finiteBase m r) (decodeArrow z) = coordinates z := by
  exact Prod.ext rfl (Prod.ext rfl
    (Span.Match.pack_cast z.2.2.property.1.symm z.2.2.property.2.symm z.2.2.val.2.2.hom))

theorem encode_decode (z : Graphs m r) : encodeArrow (decodeArrow z) = z := by
  rcases z with ⟨i,j,⟨v,h⟩⟩
  refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
  exact Prod.ext rfl (Prod.ext rfl (congrArg (fun t => t.2.2)
    (decode_coordinates (m:=m) (r:=r) ⟨i,j,⟨v,h⟩⟩)))

theorem decode_encode (p : AllArrows (finiteBase m r)) : decodeArrow (encodeArrow p) = p := by
  rcases p with ⟨x,y,f⟩
  have e : (𝟙 _ ≫ f ≫ 𝟙 _) = f := by simp
  exact congrArg (Orbifold.Arrow.mk x y) e

def graphCoordinates (f : C(FiniteNormal m r,Moduli.RootCurve m r)) (ef : f = finiteBase m r) :
    Graphs m r ≃ₜ AllArrows f := by
  subst f
  exact
    { toFun := decodeArrow
      invFun := encodeArrow
      left_inv := encode_decode
      right_inv := decode_encode
      continuous_toFun := (forget_inducing _).continuous_iff.mpr
        (coordinates_inducing.continuous.congr fun z => (decode_coordinates z).symm)
      continuous_invFun := coordinates_inducing.continuous_iff.mpr
        (forget_inducing (finiteBase m r)).continuous }

theorem graphCoordinates_comm (f : C(FiniteNormal m r,Moduli.RootCurve m r))
    (ef : f = finiteBase m r) (z : Graphs m r) :
    forgetCoordinates f (graphCoordinates f ef z) = coordinates z := by
  subst f
  exact decode_coordinates z

def arrowAtlas (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    AffineArrows m r ≃ₜ Orbifold.Arrow (Presentation m r).Obj :=
  (chartArrows m r).trans (graphCoordinates _ analytic_eq)

theorem arrowAtlas_spec (i j : TreeIndex m)
    (a : (arrowChart (tree i) (tree j) r).C) :
    forgetCoordinates (analyticBase m r) (arrowAtlas m r ⟨i,j,a⟩) =
      (⟨i,(source (tree i) (tree j) r).app a⟩,
       ⟨j,(target (tree i) (tree j) r).app a⟩,pack (analyticArrow a)) :=
  graphCoordinates_comm _ analytic_eq (chartArrows m r ⟨i,j,a⟩)

end LeanK6.Divisibility.RootComparison.Etale
end
