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

public import LeanK6.TensorNorms.WordNorms.Shield
public import LeanK6.TensorNorms.WordNorms.Mark

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # A sequence of finite stages on each space of intertwining operators -/
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 4900
namespace LeanK6.Power.Half.Double
open LeanK6.GroundField LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.TraceBounds.Center
open scoped Kronecker

open Filter
variable {p : ℕ} [Fact p.Prime]
    {H ι : Type} [Ring H] [HopfAlgebra (Local p) H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι (Local p) H} {hb : Fits b t} {N : ℕ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {U V W Z : Letter.{0} t (read b)}

structure Prism (U V : Letter.{0} t (read b)) where
  size : ℕ
  basis : ℕ → Basis (Fin size) (Local p) (Maps U V)

namespace Prism
abbrev Ix (A : Prism U V) := Fin A.size

def pairing (A : Prism U V) (B : Prism V U) (k : ℕ) : Matrix A.Ix B.Ix (Local p) :=
  Matrix.of fun i j => Matrix.trace ((A.basis k i).val * (B.basis k j).val)

inductive Staged (A : Prism U V) : (ℕ → Matrix V.V U.V (Local p)) → Prop
  | lane (i : A.Ix) : Staged A (fun k => (A.basis k i).val)
  | zero : Staged A (fun _ => 0)
  | plus {f g} : Staged A f → Staged A g → Staged A (fun k => f k + g k)
  | scale {c : ℕ → Local p} {f} : Shield c → Staged A f → Staged A (fun k => c k • f k)

end Prism

structure Loom (hb : Fits b t) (N : ℕ)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))) where
  hN : N ≠ 0
  lane : ∀ {U V}, Form b hb U → Form b hb V → Prism U V
  listed : Mark.Listed hb hs
  point : ∀ (m : Mark hb hs) i, Clean
    (fun k => ((lane m.u m.v).basis k).repr ⟨m.x,listed m⟩ i)
  comp : ∀ {U V W} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) i j a,
    Clean (fun k => ((lane u w).basis k).repr ⟨_,Maps.comp
      ((lane v w).basis k i).property ((lane u v).basis k j).property⟩ a)
  tensor : ∀ {U V W Z} (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) (z : Form b hb Z) i j a,
    Clean (fun k => ((lane (u.tensor w) (v.tensor z)).basis k).repr ⟨_,Maps.tensor b hb
      ((lane u v).basis k i).property ((lane w z).basis k j).property⟩ a)
  trace : ∀ {U V} (u : Form b hb U) (v : Form b hb V) i j,
    Clean (fun k => (lane u v).pairing (lane v u) k i j)
  inverse : ∀ {U V} (u : Form b hb U) (v : Form b hb V),
    ∃ R : ℕ → Matrix (lane v u).Ix (lane u v).Ix (Local p),
      (∀ᶠ k in atTop, R k * (lane u v).pairing (lane v u) k = 1 ∧
        (lane u v).pairing (lane v u) k * R k = 1) ∧
      ∀ i j, Clean (fun k => (N : Local p)^2 * R k i j)

end LeanK6.Power.Half.Double
