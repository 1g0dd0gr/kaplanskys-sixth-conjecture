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

public import LeanK6.Rigidity.PeriodMaps.Arrival
public import LeanK6.Rigidity.PeriodMaps.Adjoint
public import LeanK6.Rigidity.PeriodMaps.CentralRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

/-! §4.2. The path of a product slice in terms of the concrete
independent disk embeddings. The comparison of the two coefficient
maps and the homotopy identity on the periods follow from this path. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Cochain
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J) (p : List I)
  {G : Type*} [Group G]

local notation "V" => invSpace (Label.act (wordOf C p))

/-- The same uncut ribbon action as the action on the original sphere. -/
structure BraidRelations (u : Period k G (Dual k V)) where
  push : colored p →* G
  read : ∀ g, u.T (push g) = Adjoint.dualAction (artinOf C T p) g

variable {C T p} {u : Period k G (Dual k (invSpace (Label.act (wordOf C p))))} (a : BraidRelations C T p u)
  (m : ℕ) (H X : Type) [Group H]

local notation "P" => pieces C T m
local notation "A" => multiAction C T m
local notation "W" => fun i => invSpace (Action.src A i)
local notation "hit" => hits C T m (tally p)

structure TrackRows where
  b : ∀ i, BasedRestriction u H (Dual k (W i))
  L : ∀ i, H1 (b i).T →ₗ[k] X → Dual k (W i)
  anchor : ∀ i, hit i → Arrival C T p m i
  identify : ∀ i (hi : hit i), (b i).fiber = (anchor i hi).fiber.toLinearMap.dualMap
  inactive : ∀ i, ¬hit i → (b i).T = 1 ∧ (b i).fiber = 0 ∧ L i = 0
  cylinder : ∀ i j (hi : hit i) (hj : hit j) (v : DiskBraids.Disk p.length),
    DiskTrack C T m i j p.length v →
    ∀ g : colored p, g.val = (anchor j hj).braid * (v * (anchor i hi).braid⁻¹) →
      ∀ h, (b i).f h * a.push g⁻¹ = a.push g⁻¹ * (b j).f h
  natural : ∀ i j, hit i → hit j →
    SumNatural (ρ := (b j).T) (σ := (b i).T) (L j) (L i)

variable {a m H X} (t : TrackRows a m H X)

theorem TrackRows.prism {i j : (P).index}
    (f : (P).leaf i ≃ₗ[k] (P).leaf j) (hf : f ∈ (P).moves i j) (hi : hit i) :
    Nonempty (Canonical.Comparison (t.b i) (t.b j) (MonoidHom.id H) (dualMove A f hf)) := by
  have hj : hit j := (hits_move C T m (tally p) hf).mp hi
  obtain ⟨v, g, hv, hg, eq⟩ := (t.anchor i hi).joined (t.anchor j hj) f hf
  refine ⟨{
    path := a.push g⁻¹
    loops := t.cylinder i j hi hj v hv g hg
    parallel := ?_ }⟩
  intro η
  rw [t.identify i hi, t.identify j hj, a.read]
  apply LinearMap.ext
  intro x
  change η (artinOf C T p (g⁻¹)⁻¹ ((t.anchor i hi).fiber x)) =
    η ((t.anchor j hj).fiber (onInv _ _ f.toLinearMap ((A).moves f hf) x))
  rw [inv_inv, eq]

def TrackRows.rows : CentralRows C T m (tally p) u H X where
  a := t.b
  L := t.L
  identify i hi := ⟨(t.anchor i hi).fiber, t.identify i hi⟩
  inactive := t.inactive
  path := by intro i j f hf hi; exact t.prism f hf hi
  natural := t.natural

end LeanK6.PeriodMaps.Family
end
