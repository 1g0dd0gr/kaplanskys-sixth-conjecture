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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.FiniteCover
public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteAtlas
public import LeanK6.Moduli.RootStacks.Equations.Gather
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Opposite Bicategory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option synthInstance.maxSize 12200
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace FiniteFamily

variable {ι : Type} (T : ι → Site)

abbrev P := ∀ i, (T i).unop

abbrev total : Site := op (CommAlgCat.of ℂ (P T))

abbrev ev (i : ι) : P T →ₐ[ℂ] (T i).unop :=
  Pi.evalAlgHom ℂ (fun j => (T j).unop) i

abbrev part (i : ι) : T i ⟶ total T := (CommAlgCat.ofHom (ev T i)).op

theorem covering [Finite ι] : Sieve.ofArrows T (part T) ∈ etaleTopology (total T) := by
  apply covers_etale
  intro m hm
  obtain ⟨i,q,e⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
      (R:=fun j => (T j).unop) ⟨m,hm⟩
  exact ⟨T i,part T i,Sieve.ofArrows_mk T (part T) i,
    RootAlgebra.Gather.eval_etale (fun j => (T j).unop) i,
    q.asIdeal,q.isPrime,congrArg PrimeSpectrum.asIdeal e⟩

theorem cancel {Y : Site} {i : ι} (a b : Y ⟶ T i)
    (h : a ≫ part T i = b ≫ part T i) : a = b := by
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  ext x
  obtain ⟨y,hy⟩ := (Pi.evalRingHom (fun j => (T j).unop) i).surjective x
  have e := congrArg (fun f : Y ⟶ total T => f.unop.hom y) h
  change a.unop.hom (ev T i y) = b.unop.hom (ev T i y) at e
  change ev T i y = x at hy
  rw [hy] at e
  exact e

theorem disjoint {Y : Site} [Nontrivial Y.unop] {i j : ι}
    (a : Y ⟶ T i) (b : Y ⟶ T j) (h : a ≫ part T i = b ≫ part T j) : i = j := by
  by_contra hij
  let e : P T := Pi.single i 1
  have r := congrArg (fun f : Y ⟶ total T => f.unop.hom e) h
  change a.unop.hom (e i) = b.unop.hom (e j) at r
  simp [e,Pi.single_eq_of_ne (Ne.symm hij)] at r

variable (F : Base ⥤ᵖ Cat.{v,u}) [F.IsPrestack etaleTopology]

theorem empty_hom (Y : Site) [Subsingleton Y.unop] {x y : F.obj (.mk (op Y))}
    (a b : x ⟶ y) : a = b := by
  let f : ∀ _ : Empty, Y ⟶ Y := fun _ => 𝟙 _
  have cv : Sieve.ofArrows (fun _ => Y) f ∈ etaleTopology Y := by
    apply covers_etale
    intro m hm
    exact (hm.ne_top (Subsingleton.elim _ _)).elim
  apply (F.fullyFaithfulToDescentData f cv).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact i.elim

def assemble (X Y : F.DescentData (part T)) (a : ∀ i, X.obj i ⟶ Y.obj i) : X ⟶ Y where
  hom := a
  comm := by
    intro W q i j f g hf hg
    rcases subsingleton_or_nontrivial W.unop with h | h
    · exact empty_hom F W _ _
    · obtain rfl := disjoint T f g (hf.trans hg.symm)
      obtain rfl := cancel T f g (hf.trans hg.symm)
      rw [X.hom_self q f hf,Y.hom_self q f hf,Category.id_comp,Category.comp_id]

def merge [Finite ι] {x y : F.obj (.mk (op (total T)))}
    (a : ∀ i, (F.map (part T i).op.toLoc).toFunctor.obj x ⟶
      (F.map (part T i).op.toLoc).toFunctor.obj y) : x ⟶ y :=
  (F.fullyFaithfulToDescentData (part T) (covering T)).preimage (assemble T F _ _ a)

variable {X : StackOnSite.{u,v} etaleTopology} (D : Diagonal X.space)
    {K : Type} [CommRing K] [Algebra ℂ K] (x : X.space.fiber K)
    (f : ∀ i, K →ₐ[ℂ] (T i).unop) (z : ∀ i, D.U.Pt (T i).unop)

def combined : D.U.Pt (P T) :=
  Affine.push (AlgHom.pi (fun i => Affine.evaluate (z i))) D.U.universal

theorem combined_eval (i : ι) :
    Affine.push (ev T i) (combined T D z) = z i := Affine.push_evaluate _

def combinedHom [Finite ι] (e : ∀ i, D.a.obj (z i) ⟶ (X.space.pull (f i)).obj x) :
    D.a.obj (combined T D z) ⟶ (X.space.pull (AlgHom.pi f)).obj x := by
  letI := X.descent
  apply merge T X.F
  intro i
  exact D.a.along (ev T i) _ _ (combined_eval T D z i) ≫ e i ≫
    (X.space.chain (AlgHom.pi f) (ev T i)).app x

def lift [Finite ι] (e : ∀ i, D.a.obj (z i) ⟶ (X.space.pull (f i)).obj x)
    (et : ∀ i, (f i).toRingHom.Etale) : TestLift D x where
  T := CommAlgCat.of ℂ (P T)
  p := AlgHom.pi f
  etale := RootAlgebra.Gather.pi_etale f et
  z := combined T D z
  iso := combinedHom T D x f z e

end FiniteFamily

theorem isAtlas_single {X : StackOnSite.{u,v} etaleTopology} (D : Diagonal X.space)
    (h : ∀ (S : Site) (x : X.space.fiber S.unop),
      ∃ R : Sieve S, R ∈ etaleTopology S ∧ ∀ {T : Site} (f : T ⟶ S), R f →
        ∃ z : D.U.Pt T.unop, Nonempty (D.a.obj z ⟶ (X.space.pull f.unop.hom).obj x)) :
    IsAtlas (fun _ : Unit => D) := by
  intro K _ _ x
  obtain ⟨R,hR,hx⟩ := h (op (CommAlgCat.of ℂ K)) x
  obtain ⟨ι,hi,T,f,hf,et,cov⟩ := finite_cover hR
  choose z e using fun i => hx (f i) (hf i)
  let w := FiniteFamily.lift T D x (fun i => (f i).unop.hom) z
    (fun i => Classical.choice (e i)) et
  refine ⟨fun _ => w,fun m hm => ?_⟩
  obtain ⟨i,q,hq,r⟩ := cov m hm
  exact ⟨(),q.comap (FiniteFamily.ev T i).toRingHom, hq.comap _,r⟩

end LeanK6.Divisibility.Algebraic.Fibered
end
