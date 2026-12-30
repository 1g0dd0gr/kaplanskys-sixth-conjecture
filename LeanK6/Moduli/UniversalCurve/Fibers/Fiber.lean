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

public import LeanK6.Moduli.UniversalCurve.Representability.Sheaf

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter

open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}

namespace Universal

abbrev Fiber (x : CrossRatios m S) := {y : Sections m S // projection y = x}

def over (x : CrossRatios m S) : Fiber x ≃ {z : CrossRatios (m+1) S // forget z = x} :=
  Equiv.subtypeEquiv (oneMore m S) fun y => by rw [projection_eq]

def point (x : CrossRatios m S) (l : Option (Fin m)) : Fiber x :=
  ⟨mark l x,mark_projects _ _⟩

def pullback {x : CrossRatios m S} (f : T ⟶ S) (y : Fiber x) : Fiber (pull f x) :=
  ⟨restrict f y.val,(projection_restrict _ _).trans (congrArg (pull f) y.property)⟩

theorem point_pull (x : CrossRatios m S) (l : Option (Fin m)) (f : T ⟶ S) :
    pullback f (point x l) = point (pull f x) l :=
  Subtype.ext (mark_restrict _ _ _).symm

variable {d e : Data m S.unop}

def represent (p : Data.Moving d) : Sections m S := (Motion.ofData p).value

theorem represented (p : Data.Moving d) : projection (represent p) = global d := rfl

theorem represent_pull (p : Data.Moving d) (f : T ⟶ S) :
    restrict f (represent p) = represent (p.push f.unop.hom.toRingHom) := rfl

theorem represent_iff (p : Data.Moving d) (q : Data.Moving e) :
    represent p = represent q ↔ d.Rel e ∧ p.Match q := by
  rw [represent,represent,Motion.eq_iff,Motion.rel_iff]
  exact ⟨fun h => ⟨h.1 (𝟙 S) trivial trivial,h.2 (𝟙 S) trivial trivial⟩,
    fun h => ⟨fun f _ _ => h.1.push f.unop.hom.toRingHom,
      fun f _ _ => h.2.push f.unop.hom.toRingHom⟩⟩

theorem represent_augment (p : Data.Moving d) : oneMore m S (represent p) = global p.augment :=
  (Family.eq_iff _ _).mpr fun f _ _ => (p.augment_push f.unop.hom.toRingHom).symm

theorem local_value (X : Motion m S) (f : T ⟶ S) (h : X.base.domain f) :
    restrict f X.value = represent (X.moving f h) := by
  apply (Motion.eq_iff _ _).mpr
  exact fun g _ _ => (X.augment.change f h g).symm.trans
    ((X.moving f h).augment_push g.unop.hom.toRingHom)

def embed (d : Data m S.unop) : Data.Curve d ↪ Fiber (global (S:=S) d) where
  toFun := Quotient.lift (fun p : Data.Moving d => ⟨represent p,represented p⟩)
    (fun p q h => Subtype.ext ((represent_iff p q).mpr ⟨.refl _,h⟩))
  inj' := by
    intro x y h
    obtain ⟨p,rfl⟩ := Quotient.exists_rep x
    obtain ⟨q,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((represent_iff p q).mp (congrArg Subtype.val h)).2

theorem embed_point (p : Data.Moving d) :
    (embed d (Data.Moving.point p)).val = represent p := rfl

theorem embed_pull (f : T ⟶ S) (p : Data.Curve d) :
    pullback f (embed d p) = embed (d.push f.unop.hom.toRingHom)
      (Data.Moving.baseChange d f.unop.hom.toRingHom p) :=
  Quotient.inductionOn p fun _ => Subtype.ext rfl

theorem embed_marked (d : Data m S.unop) (l : Option (Fin m)) :
    embed d (Data.Moving.point (Data.Moving.marked d l)) = point (global d) l := by
  apply Subtype.ext
  apply (Motion.eq_iff _ _).mpr
  apply (Motion.rel_iff _ _).mpr
  refine ⟨Family.Rel.refl (Family.single d),?_⟩
  intro T f _ _
  change ((Data.Moving.marked d l).push f.unop.hom.toRingHom).Match
    (Data.Moving.marked (d.push f.unop.hom.toRingHom) l)
  rw [Data.Moving.push_marked]
  exact fun _ _ _ => rfl

theorem locally_embedded (z : Fiber (global (S:=S) d)) :
    ∃ P : Sieve S, P ∈ etaleTopology S ∧
      ∀ {T : Site} (f : T ⟶ S), P f →
        ∃! p : Data.Curve (d.push f.unop.hom.toRingHom),
          embed (d.push f.unop.hom.toRingHom) p = pullback f z := by
  rcases z with ⟨z,hz⟩
  obtain ⟨X,rfl⟩ := Quotient.exists_rep z
  have k : X.base.Rel (Family.single d) := (Family.eq_iff X.base (Family.single d)).mp hz
  refine ⟨X.base.domain,X.base.cover,?_⟩
  intro T f h
  let p := (X.moving f h).rebase (k f h trivial)
  have q : represent p = restrict f X.value := by
    rw [local_value X f h]
    exact (represent_iff _ _).mpr ⟨(k f h trivial).symm,Data.Moving.rebase_match _ _⟩
  refine ⟨Data.Moving.point p,Subtype.ext q,fun y e => ?_⟩
  exact (embed _).injective (e.trans (Subtype.ext q.symm))

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
