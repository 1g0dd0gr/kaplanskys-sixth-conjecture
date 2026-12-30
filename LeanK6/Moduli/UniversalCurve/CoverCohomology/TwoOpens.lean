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

public import LeanK6.Moduli.UniversalCurve.CoverCohomology.Cover

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
open scoped Classical


structure TwoOpens (K : Type) [CommRing K] where
  U : Type
  V : Type
  W : Type
  [ringU : CommRing U]
  [ringV : CommRing V]
  [ringW : CommRing W]
  [algU : Algebra K U]
  [algV : Algebra K V]
  [algW : Algebra K W]
  l : U →ₐ[K] W
  r : V →ₐ[K] W

attribute [instance] TwoOpens.ringU TwoOpens.ringV TwoOpens.ringW
  TwoOpens.algU TwoOpens.algV TwoOpens.algW

variable {K : Type} [CommRing K]

namespace TwoOpens

def ofMaps {U V W : Type} [CommRing U] [CommRing V] [CommRing W]
    [Algebra K U] [Algebra K V] [Algebra K W]
    (l : U →ₐ[K] W) (r : V →ₐ[K] W) : TwoOpens K :=
  ⟨U, V, W, l, r⟩

def swap (C : TwoOpens K) := ofMaps C.r C.l

structure Face (A B : TwoOpens K) where
  u : A.U →ₐ[K] B.U
  v : A.V →ₐ[K] B.V
  w : A.W →ₐ[K] B.W
  left : ∀ x, w (A.l x) = B.l (u x)
  right : ∀ x, w (A.r x) = B.r (v x)

variable {A B C : TwoOpens K}

structure Seam (i : Face A B) (j : Face A C) where
  b : B.U →ₐ[K] K
  c : C.U →ₐ[K] K
  agree : ∀ u, b (i.u u) = c (j.u u)
  jointU : ∀ u u', i.u u = i.u u' → j.u u = j.u u' → u = u'
  jointV : ∀ v v', i.v v = i.v v' → j.v v = j.v v' → v = v'
  liftU : ∀ x y, b x = c y → ∃ u, i.u u = x ∧ j.u u = y
  liftV : ∀ x y, (∀ (p : B.W →ₐ[K] K) (q : C.W →ₐ[K] K),
      (∀ z, p (B.l z) = b z) → (∀ z, q (C.l z) = c z) →
      (∀ w, p (i.w w) = q (j.w w)) → p (B.r x) = q (C.r y)) →
    ∃ v, i.v v = x ∧ j.v v = y
  jointW : ∀ w w', i.w w = i.w w' → j.w w = j.w w' → w = w'

theorem swap_acyclic (h : Acyclic A.r A.l) : Acyclic A.l A.r where
  constants u v e := by
    obtain ⟨a, hv, hu⟩ := h.constants v u e.symm
    exact ⟨a, hu, hv⟩
  coboundary w := by
    obtain ⟨v,u,e⟩ := h.coboundary (-w)
    exact ⟨u, v, by rw [e, add_assoc, neg_add_cancel, add_zero]⟩

end TwoOpens

end LeanK6.Divisibility.RootAlgebra.Ratios.Contraction
end
