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

public import LeanK6.Moduli.RootStacks.Equations.SewFamily
public import LeanK6.Moduli.RootStacks.Atlases.Bridge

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

open CategoryTheory Orbifold
open scoped CategoryTheory.Prod
open RootSpace
open Moduli.RootCurve

variable [NeZero r]
 
open Filter Topology
variable [Fact (2 ≤ m)]
local notation "hm" => (Fact.out : 2 ≤ m)


theorem belongs_base (x : Room m r) : x.label.proj ∈ x.base.tree.vicinity := by
  apply mem_locus.mp
  rw [← show x.base.base = forget x.label.proj from x.iso.eq]
  exact x.base.mem

def adjust (x : Room m r) : standard (belongs_base x) ⟶ x.base :=
  lift hm (belongs_base x) x.mem 1 (rotate_one _) ≫ x.iso

theorem adjust_scale (x : Room m r) (k : Index m) :
    (adjust x).scale k = rescale hm x.key x.base.tree x.label.proj k * x.iso.scale k := by
  change _ * (weightAt hm x.key 1 k).val.val * _ = _
  rw [weight_one,show (1 : Phase r).val.val = (1 : ℂ) from rfl,mul_one]

theorem adjust_continuous (k : Index m) : Continuous (fun x : Room m r => (adjust x).scale k) := by
  rw [continuous_iff_continuousAt]
  intro x
  have t := Labelled.isCoveringMap.continuous.comp (Room.cont_label (m:=m) (r:=r))
  have h := ((rescale_continuous hm x.mem (belongs_base x) k).comp
    (f:=fun z : Room m r => z.label.proj) (t.continuousAt (x:=x))).mul
    ((Room.cont_iso k).continuousAt (x:=x))
  have e : ∀ᶠ z in 𝓝 x, z.base.tree = x.base.tree :=
    (continuous_tree.comp Room.cont_base).continuousAt
      ((isOpen_discrete {(show Label m from x.base.tree)}).mem_nhds (Set.mem_singleton _))
  apply h.congr
  filter_upwards [Room.key_fixed (ContinuousMap.id _) x,e] with z a b
  change z.key = x.key at a
  rw [adjust_scale]
  exact congrArg (fun w => w * z.iso.scale k)
    (congrArg₂ (fun T U => rescale hm T U z.label.proj k) a.symm b.symm)

theorem lift_mul {T U V : Tree m} {x y z : Stable m r}
    {a : x ∈ T.vicinity} {b : y ∈ U.vicinity} {d : z ∈ V.vicinity}
    {g u w : Gauge m r} {e : rotate g y = x} {f : rotate u z = y} {v : rotate w z = x}
    (s : g * u = w) :
    (show standard a ⟶ standard b from lift hm a b g e) ≫
      (show standard b ⟶ standard d from lift hm b d u f) = lift hm a d w v := by
  subst w; exact lift_comp hm a b d e f v

theorem adjust_square {x y : Room m r} (b : Room.From x y) :
    lift hm (belongs_base x) (belongs_base y) (turns m r b.val) (Room.projects b) ≫ adjust y =
      adjust x ≫ Room.transfer b := by
  rw [adjust,adjust,Room.transfer,Category.assoc,Groupoid.inv_eq_inv,IsIso.hom_inv_id_assoc,
    ← Category.assoc,← Category.assoc]
  apply congrArg (fun z => z ≫ y.iso)
  let d := lift hm (belongs_base x) y.mem (turns m r b.val) (Room.projects b)
  exact (show _ = d from lift_mul (mul_one _)).trans
    (show _ = d from lift_mul (one_mul _)).symm

def aligned (x : Room m r) : standard (belongs_base x) ⟶ (seed x.base).curve :=
  adjust x ≫ eqToHom (seed_eq x.base).symm

theorem aligned_scale (x : Room m r) (k : Index m) : (aligned x).scale k = (adjust x).scale k := by
  change _ * (eqToHom (seed_eq x.base).symm).scale k = _
  rw [eq_scale,mul_one]

theorem aligned_square {x y : Room m r} (b : Room.From x y) :
    lift hm (belongs_base x) (belongs_base y) (turns m r b.val) (Room.projects b) ≫ aligned y =
      aligned x ≫ (transport (Room.transfer b)).complex := by
  apply RootCurve.Arrow.ext
  intro k
  change _ * (aligned y).scale k = (aligned x).scale k * ((transport (Room.transfer b)).scale k : ℂ)
  rw [aligned_scale,aligned_scale,transport_scale]
  exact congrArg (fun z => z.scale k) (adjust_square b)

end Sew

end LeanK6.Divisibility.RootAlgebra
end
