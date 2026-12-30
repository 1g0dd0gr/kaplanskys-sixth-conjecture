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

public import LeanK6.Moduli.RootStacks.Atlases.Transport
public import LeanK6.Rigidity.BoundaryForms.Filling
public import Mathlib.CategoryTheory.Pi.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

open Slots
open scoped CategoryTheory.Prod
variable {β : ℕ → ℕ}

def slotAtlas (r : ℕ) [NeZero r] (j : Slot β m) : Orbifold.Atlas :=
  letI : Fact (2 ≤ size β j.val.val) := ⟨j.property⟩
  atlas (size β j.val.val) r

abbrev Factors (β : ℕ → ℕ) (m r : ℕ) [NeZero r] :=
  (j : Slot β m) → (slotAtlas r j).Orb

def slotEquivalence (r : ℕ) [NeZero r] (j : Slot β m) :
    (slotAtlas r j).Orb ≌ (rootAtlas (size β j.val.val) r).Orb :=
  letI : Fact (2 ≤ size β j.val.val) := ⟨j.property⟩
  result

def product (β : ℕ → ℕ) (m r : ℕ) [NeZero r] : Factors β m r ≌ Parameters β m r :=
  CategoryTheory.Equivalence.pi (slotEquivalence r (β:=β) (m:=m))

abbrev read (d : Factors β m r) := (product β m r).functor.obj d

def originFactors (β : ℕ → ℕ) (m r : ℕ) [NeZero r] : Factors β m r :=
  (product β m r).inverse.obj (Slots.origin β m r)

omit [Fact (2 ≤ m)] in
theorem connected (d d' : Factors β m r) : Nonempty (d ⟶ d') := by
  obtain ⟨γ⟩ := joined β (read d) (read d')
  exact ⟨(product β m r).functor.preimage γ⟩

variable (U : Gluing (Parameters β m r) (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

abbrev atFactor (d : Factors β m r) := U.slice (read d)

def family := ((𝟭 (atlas m r).Orb).prod (product β m r).functor) ⋙ total U

theorem horizontal (d : Factors β m r) :
    atPoint (family U) d = onCurve (atFactor U d) := by
  refine Functor.hext (fun _ => rfl) ?_
  intro x y u
  apply heq_of_eq
  change (total U).map (u ×ₘ (product β m r).functor.map (𝟙 d)) = _
  rw [(product β m r).functor.map_id]
  rfl

variable (E : LocalSystem (atlas n r).Orb) (ss : E.Semisimple) (c : E.H)
include ss

theorem product_transport {d d' : Factors β m r} (γ : d ⟶ d') (b : RootCurve m r)
    (v : Directions m r) :
    pullback (atFactor U d') E (intrinsic E c) b v =
      E.parallel ((family U).map (𝟙 (point b) ×ₘ γ))
        (pullback (atFactor U d) E (intrinsic E c) b v) :=
  lemma_4_1 E ss c U ((product β m r).functor.map γ) b v

theorem at_all (d : Factors β m r) (h : pullback (atFactor U d) E (intrinsic E c) = 0)
    (d' : Factors β m r) : pullback (atFactor U d') E (intrinsic E c) = 0 := by
  obtain ⟨γ⟩ := connected d d'
  funext b
  refine LinearMap.ext fun v => ?_
  rw [product_transport U E ss c γ,h]
  exact map_zero _

theorem recover_all (h : ∀ d : Factors β m r,
    pullback (atFactor U d) E (intrinsic E c) = 0)
    (s : Parameters β m r) : pullback (U.slice s) E (intrinsic E c) = 0 := by
  funext b
  refine LinearMap.ext fun v => ?_
  have e := lemma_4_1 E ss c U ((product β m r).counitIso.hom.app s) b v
  exact e.trans ((congrArg (E.parallel _) (congrArg (fun w => w b v)
    (h ((product β m r).inverse.obj s)))).trans (map_zero _))

end LeanK6.Divisibility.RootSpace
end

