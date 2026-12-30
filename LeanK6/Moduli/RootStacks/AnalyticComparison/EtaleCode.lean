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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleCoordinates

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

abbrev ModelArrows (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  Orbifold.Arrow (Realization m r).Obj

def readCoordinates (p : ModelArrows m r) : Ambient m r :=
  ((objectHomeo m r).symm p.src.val,(objectHomeo m r).symm p.tgt.val,
    pack ((Reindex.forget (RootSpace.atlas m r) (realization m r)).map p.hom))

theorem read_inducing : IsInducing (readCoordinates (m:=m) (r:=r)) :=
  let k := ((Reindex.homeo (RootSpace.atlas m r) (realization m r)).trans
    (objectHomeo m r).symm).isInducing
  (k.prodMap (k.prodMap (IsInducing.id (X:=RootSpace.Arrows m r)))).comp
    (IsInducing.induced (Reindex.coords (RootSpace.atlas m r) (realization m r)))

abbrev familyPoint (x : (Realization m r).Obj) := (diagonal m r).a.obj x.val

def over {x y : (Realization m r).Obj} (p : x ⟶ y) : familyPoint x ⟶ familyPoint y :=
  (arrowRead (familyPoint x) (familyPoint y)).symm p

def code (p : ModelArrows m r) : (Bundle.arrows m r).C :=
  (diagonal m r).encode (over p.hom)

theorem code_normalized (p : ModelArrows m r) :
    code p = send (evaluate.map (over p.hom)) :=
  image_app (m:=m) (r:=r) (x:=p.src.val) (y:=p.tgt.val) (S:=complexPoint)
    (over p.hom) (𝟙 complexPoint)
    ⟨(roots m r).supported (lift (m:=m) (r:=r) (S:=complexPoint) p.src.val),
      (roots m r).supported (lift (m:=m) (r:=r) (S:=complexPoint) p.tgt.val)⟩

def coordsOf (a : (Bundle.arrows m r).C) : Ambient m r :=
  coordinates (chartArrows m r ((arrowHomeo m r).symm a))

theorem coordsOf_inducing : IsInducing (coordsOf (m:=m) (r:=r)) :=
  coordinates_inducing.comp
    ((chartArrows m r).isInducing.comp (arrowHomeo m r).symm.isInducing)

theorem coordsOf_send {x y : Local m r complexPoint} (p : x ⟶ y) :
    coordsOf (send p) = (normalPoint x,normalPoint y,pack (Slice.Arrow.complex p)) := by
  change coordinates (chartArrows m r ((arrowHomeo m r).symm
    (arrowHomeo m r ⟨x.index,y.index,edge p⟩))) = _
  rw [Homeomorph.symm_apply_apply]
  exact chart_edge p

theorem coordsOf_code (p : ModelArrows m r) :
    coordsOf (code p) = readCoordinates p := by
  rw [code_normalized,coordsOf_send,readCoordinates,objectHomeo_symm,objectHomeo_symm]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  exact congrArg pack ((arrowRead (familyPoint p.src) (familyPoint p.tgt)).apply_symm_apply
    ((Reindex.forget (RootSpace.atlas m r) (realization m r)).map p.hom))

theorem code_inducing : IsInducing (code (m:=m) (r:=r)) := by
  apply (IsInducing.of_comp_iff (coordsOf_inducing (m:=m) (r:=r))).mp
  rw [show (coordsOf (m:=m) (r:=r)) ∘ code = readCoordinates from funext coordsOf_code]
  exact read_inducing

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
