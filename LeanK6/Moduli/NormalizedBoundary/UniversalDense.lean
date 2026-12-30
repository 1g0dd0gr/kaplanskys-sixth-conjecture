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

public import LeanK6.Moduli.NormalizedBoundary.Recognition
public import LeanK6.Moduli.RootStacks.AnalyticComparison.FiniteCover
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

variable {S T U : Site}

theorem flat_base_change (f : T ⟶ S) (g : U ⟶ S)
    (hf : Function.Injective f.unop.hom) (hg : g.unop.hom.toRingHom.Flat) :
    ∃ (V : Site) (a : V ⟶ T) (b : V ⟶ U), a ≫ f = b ≫ g ∧ Function.Injective b.unop.hom := by
  let i : CommRingCat.of S.unop ⟶ CommRingCat.of T.unop := CommRingCat.ofHom f.unop.hom.toRingHom
  let j : CommRingCat.of S.unop ⟶ CommRingCat.of U.unop := CommRingCat.ofHom g.unop.hom.toRingHom
  let B := Limits.pushout i j
  let p := Limits.pushout.inl i j
  let q := Limits.pushout.inr i j
  have e (z : S.unop) : p (f.unop.hom z) = q (g.unop.hom z) :=
    congrArg (fun h : CommRingCat.of S.unop ⟶ B => h z) (show i ≫ p = j ≫ q from Limits.pushout.condition)
  let : Algebra ℂ B := (p.hom.comp (algebraMap ℂ T.unop)).toAlgebra
  let a : T.unop →ₐ[ℂ] B := {p.hom with commutes' := fun _ => rfl}
  let b : U.unop →ₐ[ℂ] B := {q.hom with
    commutes' := by
      intro z
      have h := e (algebraMap ℂ S.unop z)
      rw [AlgHom.commutes,AlgHom.commutes] at h
      exact h.symm}
  refine ⟨op (CommAlgCat.of ℂ B),(CommAlgCat.ofHom a).op,(CommAlgCat.ofHom b).op,?_,
    CommRingCat.inr_injective_of_flat i j hf hg⟩
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact AlgHom.ext e

variable {m r : ℕ} [Fact (2 ≤ m)] {W : Ambient m r S}

def flatPart (W : Ambient m r S) : Sieve S where
  arrows := fun {T} f => ∃ (U : Site) (a : U ⟶ S) (b : T ⟶ U),
    W.domain a ∧ a.unop.hom.toRingHom.Flat ∧ b ≫ a = f
  downward_closed := by
    rintro T V f ⟨U,a,b,ha,hb,rfl⟩ g
    exact ⟨U,a,g ≫ b,ha,hb,rfl⟩

theorem flat_cover (W : Ambient m r S) : flatPart W ∈ etaleTopology S := by
  apply covers_etale
  intro p hp
  obtain ⟨U,a,h,k,q,hq,e⟩ := jointly_of_mem W.cover p hp
  exact ⟨U,a,⟨U,a,𝟙 _,h,(RingHom.Etale.iff_flat_and_formallyUnramified.mp k).1,rfl⟩,k,q,hq,e⟩

theorem reflect (f : T ⟶ S) (hf : Function.Injective f.unop.hom)
    (e : Components (Cut m) S.unop) (h : Equations (W.restrict f) (e.pull f)) :
    Equations W e := by
  refine Equations.closed (flat_cover W) ?_
  rintro V p hp ⟨U,a,b,ha,flat,rfl⟩ D
  obtain ⟨Z,i,j,eq,hj⟩ := flat_base_change f a hf flat
  have v (g : Z ⟶ S) (k : W.domain g) (u : i ≫ f = g) :
      (e.pull g).val D * (read (W.obj g k)).sectionVal (.inr D) = 0 := by
    subst g
    exact h i k D
  have l := (Equations.change (W:=W) (e:=e) a ha j D).mpr (v _ _ eq)
  exact (Equations.change (W:=W) (e:=e) a ha b D).mp (by
    rw [(map_eq_zero_iff _ hj).mp l,map_zero])

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
