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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleCode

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

open Algebraic RootAlgebra SiteCover Topology

namespace Bundled
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

abbrev objects (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (Realization m r).Obj ≃ₜ (Bundle.objects m r).C :=
  Reindex.homeo (RootSpace.atlas m r) (realization m r)

theorem code_src (p : ModelArrows m r) :
    (Bundle.source m r).app (code p) = p.src.val :=
  (diagonal m r).start (over p.hom)

theorem code_tgt (p : ModelArrows m r) :
    (Bundle.target m r).app (code p) = p.tgt.val :=
  (diagonal m r).stop (over p.hom)

theorem code_injective : Function.Injective (code (m:=m) (r:=r)) := by
  rintro ⟨x,y,p⟩ ⟨z,w,q⟩ e
  have a : x = z := (objects m r).injective ((code_src (m:=m) (r:=r) ⟨x,y,p⟩).symm.trans
    ((congrArg (Bundle.source m r).app e).trans (code_src (m:=m) (r:=r) ⟨z,w,q⟩)))
  have b : y = w := (objects m r).injective ((code_tgt (m:=m) (r:=r) ⟨x,y,p⟩).symm.trans
    ((congrArg (Bundle.target m r).app e).trans (code_tgt (m:=m) (r:=r) ⟨z,w,q⟩)))
  subst z w
  exact congrArg (Orbifold.Arrow.mk x y)
    ((arrowRead (familyPoint x) (familyPoint y)).symm.injective
      (((diagonal m r).equiv (x:=x.val) (y:=y.val)).injective (Subtype.ext e)))

theorem code_surjective : Function.Surjective (code (m:=m) (r:=r)) := by
  intro a
  obtain ⟨x,y,p,e⟩ := (diagonal m r).encoded a
  let k := arrowRead ((diagonal m r).a.obj x) ((diagonal m r).a.obj y)
  refine ⟨⟨⟨x⟩,⟨y⟩,k p⟩,?_⟩
  exact (congrArg (diagonal m r).encode (k.symm_apply_apply p)).trans e

def arrowEquiv (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    ModelArrows m r ≃ (Bundle.arrows m r).C :=
  Equiv.ofBijective code ⟨code_injective,code_surjective⟩

def arrows (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    ModelArrows m r ≃ₜ (Bundle.arrows m r).C where
  toEquiv := arrowEquiv m r
  continuous_toFun := code_inducing.continuous
  continuous_invFun := code_inducing.continuous_iff.mpr
    (continuous_id.congr fun a => ((arrowEquiv m r).apply_symm_apply a).symm)

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
