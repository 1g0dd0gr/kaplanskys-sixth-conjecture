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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.SiteAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {X : Space.{u,v}} {ι : Type} {c : ι → Representable X}
    {S : Affine} {n : ℕ}

theorem IsAtlas.covered (c : ι → Representable X) (h : IsAtlas (fun i => (c i).toDiagonal)) :
    Covered c := by
  intro S n s x
  obtain ⟨W,hW⟩ := h S.Coord x
  choose V e p hp he using fun i => Affine.exists_etale_presentation (W i).p (W i).etale
  choose z hz using fun i =>
    Regular.exists_app_universal (Affine.push (e i).toAlgHom (W i).z)
  have full : SiteCover.OnPrimes p := by
    intro m hm
    obtain ⟨i,q,hq,rfl⟩ := hW m hm
    exact ⟨i,Affine.prime_of_presentation (e i) (p i) (hp i) hq⟩
  refine ⟨⟨V,fun i => s.of_etale (p i) (he i),p,fun i => Etale.of_ringHomEtale _ (he i),
    SiteCover.points_of_primes p full,z⟩,fun i => ?_⟩
  change Nonempty ((c i).a.obj ((z i).app (V i).universal) ⟶ (X.pull (p i).pullCoord).obj x)
  rw [hz,hp]
  exact ⟨(W i).liftAlong (e i).toAlgHom⟩

namespace Neighborhoods

variable (V : Neighborhoods c S n) (s : Smooth S n)

include s in
theorem algebraic (i : ι) : (V.p i).pullCoord.toRingHom.Etale :=
  (V.etale i).ringHomEtale (V.smooth i) s

include s in
theorem onPrimes : SiteCover.OnPrimes V.p :=
  (SiteCover.points_iff_primes V.p (V.algebraic s)).mp V.cover

include s in
theorem covering : SiteCover.sieve V.p ∈ etaleTopology (SiteCover.spec S) :=
  SiteCover.covering V.p (V.algebraic s) V.cover

end Neighborhoods

theorem Covered.site (h : Covered c) (s : Smooth S n) (x : X.fiber S.Coord) :
    ∃ W : ∀ i, TestLift (c i).toDiagonal x, ∀ m : Ideal S.Coord, m.IsPrime →
      ∃ i, ∃ q : Ideal (W i).T, q.IsPrime ∧ q.comap (W i).p.toRingHom = m := by
  obtain ⟨V,t⟩ := h S n s x
  exact ⟨fun i => ⟨CommAlgCat.of ℂ (V.W i).Coord,(V.p i).pullCoord,V.algebraic s i,
    (V.z i).app (V.W i).universal,(t i).some⟩,V.onPrimes s⟩


end LeanK6.Divisibility.Algebraic.Fibered
end
