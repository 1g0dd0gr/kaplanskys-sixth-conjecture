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

public import LeanK6.Moduli.UniversalCurve.Fibers.Geometric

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

theorem disjoint [Nontrivial S.unop] (hm : 2 ≤ m) (x : CrossRatios m S) :
    Function.Injective (point x) := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  intro k l h
  have g : (Motion.marked X k).augment.Rel (Motion.marked X l).augment :=
    (Motion.eq_iff (Motion.marked X k) (Motion.marked X l)).mp
    (congrArg Subtype.val h)
  by_contra ne
  apply (zero_ne_one : (0 : S.unop) ≠ 1)
  apply Frame.Transport.unique_scalar X.cover
  intro T f h
  rcases subsingleton_or_nontrivial T.unop with c|c
  · exact Subsingleton.elim _ _
  exact (ne (Data.Moving.disjoint hm (X.data f h) ((Data.Moving.augment_iff.mp
    (g f h h)).2))).elim

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra ℂ K]

theorem trivialize (x : CrossRatios m (spec K)) : ∃ d : Data m K, global (S:=spec K) d = x := by
  obtain ⟨X,rfl⟩ := Quotient.exists_rep x
  have h := geometric_cover K _ X.cover (𝟙 _)
  exact ⟨X.data _ h,(X.local_value _ h).symm.trans (pull_id _)⟩

theorem embed_surjective (d : Data m K) :
    Function.Surjective (embed (S:=spec K) d) := by
  intro z
  obtain ⟨P,h,g⟩ := locally_embedded z
  obtain ⟨p,hp,_⟩ := g (𝟙 _) (geometric_cover K _ h (𝟙 _))
  exact ⟨p,Subtype.ext ((congrArg Subtype.val hp).trans (restrict_id z.val))⟩

def geometricFiber (d : Data m K) : Data.Curve d ≃ Fiber (global (S:=spec K) d) :=
  Equiv.ofBijective (embed (S:=spec K) d) ⟨(embed (S:=spec K) d).injective,embed_surjective d⟩

def geometricForget (d : Data m K) : Data.Curve d ≃
    {z : CrossRatios (m+1) (spec K) // forget z = global (S:=spec K) d} :=
  (geometricFiber d).trans (over _)

theorem geometricForget_apply {d : Data m K} (p : Data.Moving d) :
    (geometricForget d (Data.Moving.point p)).val = global (S:=spec K) p.augment :=
  represent_augment (S:=spec K) p

theorem geometric_mark (d : Data m K) (l : Option (Fin m)) :
    geometricFiber d (Data.Moving.point (Data.Moving.marked d l)) = point (global (S:=spec K) d) l :=
  embed_marked (S:=spec K) d l

theorem geometric_change {L : Type} [Field L] [IsAlgClosed L] [Algebra ℂ L]
    (d : Data m K) (f : K →ₐ[ℂ] L) (p : Data.Curve d) :
    pullback (CommAlgCat.ofHom f).op (geometricFiber d p) =
      geometricFiber (d.push f.toRingHom) (Data.Moving.baseChange d f.toRingHom p) :=
  embed_pull (d:=d) (S:=spec K) (T:=spec L) (CommAlgCat.ofHom f).op p

end Universal

end LeanK6.Divisibility.RootAlgebra.Ratios
end
