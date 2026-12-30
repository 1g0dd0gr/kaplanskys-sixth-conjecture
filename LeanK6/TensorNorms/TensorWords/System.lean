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

public import LeanK6.TensorNorms.FiniteSubsets.Words

/-! # §5.4. Norms on words in the chosen simple objects -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Exhaust LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p
local notation "O" => W.obj hs L hb

attribute [local implicit_reducible] W.obj

/-- Data of the norm estimate restricted to syntactic words. -/
structure System (b : Basis ι (Local p) H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (L : S → Letter.{0} t (read b)) (N : ℕ) where
  hN : N ≠ 0
  r : ∀ u v : W S, Maps (W.obj hs L hb u) (W.obj hs L hb v) → WithTop ℝ
  norm : ∀ u v, IsNorm (ν p) (r u v)
  gap : ∀ u v (e : Maps (W.obj hs L hb v) (W.obj hs L hb u) ≃ₗ[K]
    Dual K (Maps (W.obj hs L hb u) (W.obj hs L hb v))),
    (∀ f g, e f g = Matrix.trace (f.val * g.val)) →
    PairingGap (ν p) (r u v) (r v u) e (ν p ((N : K)^2))
  comp : ∀ u v w (g : Maps (W.obj hs L hb v) (W.obj hs L hb w))
    (f : Maps (W.obj hs L hb u) (W.obj hs L hb v)),
    r v w g + r u v f ≤ r u w ⟨g.val * f.val, Maps.comp g.property f.property⟩
  tensor : ∀ u v w z (f : Maps (W.obj hs L hb u) (W.obj hs L hb v))
    (g : Maps (W.obj hs L hb w) (W.obj hs L hb z)),
    r u v f + r w z g ≤ r (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val, Maps.tensor b hb f.property g.property⟩

namespace System
variable (M : System b hb hs L N)

def Support (u v : W S) (f : Matrix (O v).V (O u).V K) : Prop :=
  ∃ h : f ∈ Maps (O u) (O v), 0 ≤ M.r u v ⟨f,h⟩

/-- Structural maps of words have nonnegative norm. -/
structure Ribbon : Prop where
  ident : ∀ u, M.Support u u 1
  inc : ∀ {n} (u : Fin n → W S) (i),
    M.Support (u i) (.sum u) (insertCell (fun i => O (u i)) i)
  proj : ∀ {n} (u : Fin n → W S) (i),
    M.Support (.sum u) (u i) (removeCell (fun i => O (u i)) i)
  assoc : ∀ u v w : W S,
    M.Support ((u.tensor v).tensor w) (u.tensor (v.tensor w))
      (perm K (Equiv.prodAssoc (O u).V (O v).V (O w).V)) ∧
    M.Support (u.tensor (v.tensor w)) ((u.tensor v).tensor w)
      (perm K (Equiv.prodAssoc (O u).V (O v).V (O w).V).symm)
  lunit : ∀ u : W S,
    M.Support (.tensor .unit u) u (perm K (Equiv.punitProd (O u).V)) ∧
    M.Support u (.tensor .unit u) (perm K (Equiv.punitProd (O u).V).symm)
  runit : ∀ u : W S,
    M.Support (u.tensor .unit) u (perm K (Equiv.prodPUnit (O u).V)) ∧
    M.Support u (u.tensor .unit) (perm K (Equiv.prodPUnit (O u).V).symm)
  dunit : M.Support (.dual .unit) .unit (1 : Matrix Unit Unit K) ∧
    M.Support .unit (.dual .unit) (1 : Matrix Unit Unit K)
  reverse : ∀ u v : W S,
    M.Support ((u.tensor v).dual) (v.dual.tensor u.dual)
      (perm K (Equiv.prodComm (O u).V (O v).V)) ∧
    M.Support (v.dual.tensor u.dual) ((u.tensor v).dual)
      (perm K (Equiv.prodComm (O u).V (O v).V).symm)
  pivot : ∀ u : W S, M.Support u u.dual.dual (1 : Matrix (O u).V (O u).V K) ∧
    M.Support u.dual.dual u (1 : Matrix (O u).V (O u).V K)
  braid : ∀ u v : W S, M.Support (u.tensor v) (v.tensor u) (cross (O u).A (O v).R)
  unbraid : ∀ u v : W S, M.Support (v.tensor u) (u.tensor v)
    (inverseCross (O u).A (O v).R (antipode (read b)))
  cup : ∀ u : W S, M.Support .unit (u.dual.tensor u) (Duality.cup K (O u).V)
  cupLeft : ∀ u : W S, M.Support .unit (u.tensor u.dual) (Duality.cup K (O u).V)
  capLeft : ∀ u : W S, M.Support (u.dual.tensor u) .unit (Duality.cap K (O u).V)
  cap : ∀ u : W S, M.Support (u.tensor u.dual) .unit (Duality.cap K (O u).V)

end System
end LeanK6.AllWords
