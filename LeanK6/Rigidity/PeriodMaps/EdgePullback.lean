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

public import LeanK6.Rigidity.PeriodMaps.CentralRows
public import LeanK6.Rigidity.PeriodMaps.PrimitiveValues

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 185000

/-! The chamber comparisons use the same coefficient identifications
as the based maps of fundamental groups. Naturality is imposed on the
canonical lift of an arbitrary class under the algebraic restriction.
The identification of the particular classes follows from transport. -/
noncomputable section
namespace LeanK6.PeriodMaps.Canonical
open Module Cochain

variable {k : Type} {E G : Type*} [Field k] [AddCommGroup E] [Module k E] [Group G]
  {u : Period k G E}
  {H L D F : Type} [Group H] [Group L]
  [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]

def BasedRestriction.restrictTo (a : BasedRestriction u L F) (π : H →* L) :
    BasedRestriction u H F where
  f := a.f.comp π
  T := a.T.comp π
  fiber := a.fiber
  flat h := a.flat (π h)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X} {y y' : Y}
  (a : BasedRestriction u H (Dual k D)) (b : BasedRestriction u L (Dual k F))
  (A : H1 a.T →ₗ[k] X → Dual k D) (B : H1 b.T →ₗ[k] Y → Dual k F)
  (v : F →ₗ[k] D) (p : Path x x') (q : Path y y')

structure EdgePullback where
  π : H →* L
  path : Comparison (b.restrictTo π) a (MonoidHom.id H) v.dualMap
  lift : H1 (b.T.comp π) →ₗ[k] X → Dual k F
  natural : SumNatural (ρ := a.T) (σ := b.T.comp π) A lift
  pullback : ∀ (d : H1 b.T) s t,
    lift (restrict b.T π d) (p s) - lift (restrict b.T π d) (p t) = B d (q s) - B d (q t)

variable {a b A B v p q}

theorem EdgePullback.compare (e : EdgePullback a b A B v p q)
    (ha : Function.Surjective a.fiber) (z : F) :
    LeanK6.PeriodMaps.Family.edgeAgreement (fun s => A (cls a.period) s (v z))
      (fun s => B (cls b.period) s z) p q := by
  intro s t
  have h := e.pullback (cls b.period) s t
  have hl (r : X) : e.lift (restrict b.T e.π (cls b.period)) r = v.dualMap (A (cls a.period) r) := by
    have hr : restrict b.T e.π (cls b.period) = cls (b.restrictTo e.π).period := rfl
    rw [hr, ← e.path.identifies ha]
    exact e.natural.map v.dualMap (e.path.intertwines ha) (cls a.period) r
  rw [hl, hl, ← map_sub] at h
  exact LinearMap.congr_fun h z

end LeanK6.PeriodMaps.Canonical
