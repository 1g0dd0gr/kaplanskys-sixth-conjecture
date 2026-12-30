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

public import LeanK6.Rigidity.PeriodMaps.RowCells
public import LeanK6.Rigidity.PeriodMaps.TrackRows
public import LeanK6.Rigidity.PeriodMaps.EdgePullback
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6600

/-! §§4.2–4.3. The based maps of the two sides of a clutching square
are conjugate along the ordinary path assembling the uncut word.
We deduce compatibility of the coefficient maps from the Artin track. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral Cochain Canonical FourFaces
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids

variable {k : Type} [Field k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {I : Type} [DecidableEq I] (C : I → Label k J) (T : Crossing k J)

local notation "P" => pieces C T
local notation "A" => multiAction C T
local notation "U" => fun q => Label.X (wordOf C q)
local notation "W" => fun m i => invSpace (Action.src (A m) i)
local notation "R" => rows C T
local notation "J₀" => joinRows C T

def GlueTrack (i : (P 4).index) (l : Fin 5) (n : ℕ) (g : DiskBraids.Disk n) : Prop :=
  if l.val = 4 then RotationTrack C T 3 i n g else g = 1

theorem glue_cell (i : (P 4).index) (l : Fin 5) {n : ℕ} (hn : (R 4 i).length = n) :
    ∃ g : DiskBraids.Disk n, GlueTrack C T i l n g ∧
      ∀ x, braidOf C T n g (cell C (R 4 i) (J₀ 4 i x)) =
        cell C (R 3 (RibbonOperators.merge C T i l)) (J₀ 3 (RibbonOperators.merge C T i l) (RibbonOperators.glueRaw C T i l x)) := by
  fin_cases l
  · refine ⟨1, rfl, fun x => ?_⟩
    rw [map_one]
    exact adj_cell C T 3 i 0 x
  · refine ⟨1, rfl, fun x => ?_⟩
    rw [map_one]
    exact adj_cell C T 3 i 1 x
  · refine ⟨1, rfl, fun x => ?_⟩
    rw [map_one]
    exact adj_cell C T 3 i 2 x
  · refine ⟨1, rfl, fun x => ?_⟩
    rw [map_one]
    exact adj_cell C T 3 i 3 x
  · obtain ⟨g,hg,h⟩ := rotation_cell C T 3 i hn
    exact ⟨g,hg,fun x => (h x).trans (adj_cell C T 3 (RibbonOperators.shiftRows C T 3 i) 0 _)⟩

variable {C T} {p : List I} {m n : ℕ} {G : Type*} [Group G]
  {u : Period k G (Dual k (invSpace (Label.act (wordOf C p))))}
  {law : BraidRelations C T p u}
  {H L X Y : Type} [Group H] [Group L] [TopologicalSpace X] [TopologicalSpace Y]
  {x x' : X} {y y' : Y} (a : TrackRows law m H X) (b : TrackRows law n L Y)
  (i : (pieces C T m).index) (j : (pieces C T n).index) (hi : hits C T m (tally p) i) (hj : hits C T n (tally p) j)
  (shape : DiskBraids.Disk p.length → Prop) (s : Path x x') (t : Path y y')

structure TrackEdge where
  π : H →* L
  cylinder : ∀ v, shape v → ∀ g : colored p,
    g.val = (a.anchor i hi).braid * (v * (b.anchor j hj).braid⁻¹) →
    ∀ h, (b.b j).f (π h) * law.push g⁻¹ = law.push g⁻¹ * (a.b i).f h
  lift : H1 ((b.b j).T.comp π) →ₗ[k] X → Dual k (W n j)
  natural : SumNatural (ρ := (a.b i).T) (σ := (b.b j).T.comp π) (a.L i) lift
  pullback : ∀ d z w,
    lift (restrict (b.b j).T π d) (s z) - lift (restrict (b.b j).T π d) (s w) =
      b.L j d (t z) - b.L j d (t w)

variable {a b i j hi hj shape s t}

def TrackEdge.edge (c : TrackEdge a b i j hi hj shape s t)
    (f : (P n).leaf j ≃ₗ[k] (P m).leaf i)
    (hf : Equivariant ((A n).src j) ((A m).src i) f.toLinearMap)
    (move : (R n j).length = p.length →
      ∃ v : DiskBraids.Disk p.length, shape v ∧
        ∀ z, braidOf C T p.length v (cell C (R n j) (J₀ n j z)) = cell C (R m i) (J₀ m i (f z))) :
    EdgePullback (a.b i) (b.b j) (a.L i) (b.L j)
      (onInv _ _ f.toLinearMap hf) s t := by
  let d := b.anchor j hj
  let e := a.anchor i hi
  let v := (move d.size).choose
  have hv := (move d.size).choose_spec
  let F := ((J₀ n j).symm.trans f).trans (J₀ m i)
  have hF : Tracks C T v F := by
    intro z
    obtain ⟨z,rfl⟩ := (J₀ n j).surjective z
    simpa only [F, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hv.2 z
  have ht := (d.track.inv.cat hF).cat e.track
  let g : colored p := ⟨_, ht.labels⟩
  refine {
    π := c.π
    path := {
      path := law.push g⁻¹
      loops := c.cylinder v hv.1 g rfl
      parallel := ?_ }
    lift := c.lift
    natural := c.natural
    pullback := c.pullback }
  intro η
  change (b.b j).fiber (u.T (law.push g⁻¹) η) =
    (onInv _ _ f.toLinearMap hf).dualMap ((a.b i).fiber η)
  rw [b.identify j hj, a.identify i hi, law.read]
  apply LinearMap.ext
  intro z
  change η (artinOf C T p (g⁻¹)⁻¹ (d.fiber z)) = η (e.fiber (onInv _ _ f.toLinearMap hf z))
  rw [inv_inv]
  apply congrArg η
  apply Subtype.ext
  rw [Tracks.artin (g:=g) ht]
  simp only [F, LinearEquiv.trans_apply, Arrival.read, onInv_val, LinearEquiv.symm_apply_apply]
  rfl

end LeanK6.PeriodMaps.Family
end
