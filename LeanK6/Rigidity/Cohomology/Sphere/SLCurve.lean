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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialPathMap
public import LeanK6.Rigidity.Cohomology.Sphere.FramedSpherical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.6. Closed affine paths in the diagonal sphere quotient. -/

namespace LeanK6.PeriodMaps.Sphere.Geo

open Atlas ColoredDisk Endpoint

/-- The quotient projection used to map paths into the orbit space. -/
theorem Endpoint.Action.cont {P X : Type*} [Group P] [TopologicalSpace X]
    (A : Action P X) : Continuous A.project :=
  isQuotientMap_quotient_mk'.continuous

namespace Special

private theorem close_loop {P X Z : Type} [Group P] [Finite P]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Z]
    {q : X → Z} (D : Deck q P) {x : X} (a : Path x x) :
    close D x ⟨1, Quotient.mk _ (a.cast rfl (D.one x))⟩ = PathClasses.loop (a.map D.cont) := by
  rw [close_mk]
  rfl

/-- On a closed product path the endpoint equivalence remembers just the first
coordinate. Simple connectivity of SL is built into `endpoint`. -/
private theorem endpoint_loop_prod {J : Type} [Fintype J] [DecidableEq J]
    (P : Subgroup (Equiv.Perm J)) {F : Type} [TopologicalSpace F] [T2Space F]
    (A : Action P F) (x : F) (y : SL J) (b : Path x x) (v : Path y y) :
    endpoint P A x y (PathClasses.loop ((b.prod v).map (sphereAction P A).cont)) =
      ⟨1, Quotient.mk _ (b.cast rfl (A.one x))⟩ := by
  letI := hausdorff_SL (J := J)
  let D := sphereDeck P A
  let C := closeEquiv D (x, y)
  let r : Routes D (x, y) := ⟨1, Quotient.mk _ ((b.prod v).cast rfl (D.one (x, y)))⟩
  have hc : C r = PathClasses.loop ((b.prod v).map (sphereAction P A).cont) :=
    close_loop D (b.prod v)
  rw [← hc]
  change leftRoute A (decor P) x y (C.symm (C r)) = _
  rw [C.symm_apply_apply]
  rfl

/-- Projecting the mapped affine loop together with any closed SL path
represents the affine push in the fundamental group of the sphere quotient. -/
theorem affine_push_loop {α : Type*} (w : List α) {F : Type} [TopologicalSpace F] [T2Space F]
    (A : Action (young w.get) F) (u : C(FramedLifts.Ordered w.length, F))
    (h : ∀ g x, u (FramedLifts.relabel g.val x) = A.move g (u x))
    (y : SL (Fin w.length)) (a : Path (affineSource w) (affineSource w)) (v : Path y y) :
    affine_push w A u h y (PathClasses.loop (a.map (FramedLifts.deck w).cont)) =
      PathClasses.loop (((a.map u.continuous).prod v).map (sphereAction (young w.get) A).cont) := by
  apply (endpoint (young w.get) A (u (affineSource w)) y).injective
  rw [endpoint_loop_prod, ← close_loop (FramedLifts.deck w) a]
  exact affine_push_tracks w A u h y 1 a

end Special

namespace SphericalChart

/-- The closed-loop formula at the normalized spherical basepoint. -/
theorem framedSpherePush_loop {α : Type*} (w : List α) (hlen : 3 ≤ w.length)
    (y : Special.SL (Fin w.length))
    (a : Path (Special.affineSource w) (Special.affineSource w)) (v : Path y y) :
    framedSpherePush w hlen y (PathClasses.loop (a.map (FramedLifts.deck w).cont)) =
      PathClasses.loop (((a.map (byLength w.length hlen).normalize.continuous).prod v).map
        (Special.sphereAction (young w.get) (lengthAction w hlen)).cont) :=
  Special.affine_push_loop w (lengthAction w hlen) (byLength w.length hlen).normalize
    (fun g x => (byLength w.length hlen).equivariant g.val x) y a v

end SphericalChart

end LeanK6.PeriodMaps.Sphere.Geo
