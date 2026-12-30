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

public import LeanK6.Moduli.RootStacks.Equations.SewLine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Pivot Orbifold
variable {T U : Tree m} {G' : Tree n} [NeZero r]

theorem marking_same (hm : 2 ≤ m) {x y : Stable m r} (a : x ∈ T.vicinity)
    (b : y ∈ U.vicinity) {g : Gauge m r} (e : rotate g y = x) (i : Option (Fin m)) :
    (T.marking hm i).Same (U.marking hm i) (forget x) :=
  (Distance.marking_at hm (mem_locus.mpr a) i).same
    (Distance.marking_at hm (mem_locus.mpr (RootCurve.belongs b e)) i)

theorem scale_none (hm : 2 ≤ m) (T U : Tree m) (x : Stable m r) (g : Gauge m r) :
    scale hm T U x g (.inl none) = ray (T.marking hm none) (U.marking hm none) x g := rfl

theorem scale_some (hm : 2 ≤ m) {x : Stable m r} (a : x ∈ T.vicinity) (b : x ∈ U.vicinity)
    (g : Gauge m r) (i : Fin m) :
    scale hm T U x g (.inl (some i)) = ((g.val i i).val.val *
      ray (T.marking hm (some i)) (U.marking hm (some i)) x g)⁻¹ := by
  let A := T.marking hm (some i)
  let B := U.marking hm (some i)
  have e : A.Same B (forget x) := marking_same hm a b (rotate_one _) _
  have q : B.quotientRoot A x = (A.quotientRoot B x)⁻¹ :=
    inv_eq_of_mul_eq_one_right ((Distance.chain e.le e.symm.le).trans (Distance.unit _ _)) |>.symm
  change B.quotientRoot A x * (↑(g.val i i * B.factor g).val⁻¹ : ℂ) =
    ((g.val i i).val.val * (A.quotientRoot B x * (B.factor g).val.val))⁻¹
  rw [q,Units.val_inv_eq_inv_val]
  change _ * ((g.val i i).val.val * (B.factor g).val.val)⁻¹ = _
  rw [← mul_inv]; congr 1; ac_rfl

theorem finite_motion {p : Focus n m} {i : Fin n} {j : Fin m}
    {hm : 2 ≤ m} {hn : 2 ≤ n} {x x' : Stable m r} {z : Stable n r}
    (u : Pivot p T (G.marking hn (some i)) (T.marking hm (some j)))
    (v : Pivot p U (G'.marking hn (some i)) (U.marking hm (some j)))
    (a : p.Aligned z x) (b : x ∈ T.vicinity) (d : x' ∈ U.vicinity)
    (hz : z ∈ G.vicinity) (hz' : z ∈ G'.vicinity)
    {g : Gauge m r} {w : Gauge n r} {c : Phase r}
    (t : p.Balanced w g c) (e : rotate g x' = x) (diag : w.val i i * c = g.val j j) :
    scale hn G G' z w (.inl (some i)) * (v.root x')⁻¹ =
      (u.root x)⁻¹ * scale hm T U x g (.inl (some j)) := by
  have l := u.motion v a b d (marking_same hm b d e _).le t e
  have fd : (w.val i i).val.val * c.val.val = (g.val j j).val.val :=
    congrArg (fun d => d.val.val) diag
  rw [scale_some hn hz hz',scale_some hm b (RootCurve.belongs d e),← mul_inv,← mul_inv]
  congr 1
  rw [mul_assoc,l,← fd]
  ring

end Sew

end LeanK6.Divisibility.RootAlgebra
end
