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

public import LeanK6.Rigidity.Boundary.Coords
public import LeanK6.Rigidity.Boundary.Chamber
public import LeanK6.Rigidity.Pentagon.Center

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanK6.Divisibility.BoundaryRigidity.RealLift
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open Topology Filter Pentagon
open scoped unitInterval

variable {r : ℕ} [NeZero r]

theorem interval_bijective :
    Function.Bijective (fun t : I => (⟨Spheres.edge r t, edge_chamber t⟩ : ↥(chamber 3 r))) := by
  constructor
  · intro s t e
    have g : Spheres.edge r s = Spheres.edge r t := congrArg Subtype.val e
    have h := edge_value (r:=r) s
    rw [g,edge_value] at h
    exact Subtype.ext (sub_right_injective
      (coord_inj (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr s.property.2) h)).symm
  · intro y
    obtain ⟨t,h⟩ := restrict_arc (id : Fin 3 → Fin 3) strictMono_id y.property
    change y.val.val = arc r t at h
    refine ⟨unitInterval.symm t, Subtype.ext (Subtype.ext ?_)⟩
    change (Spheres.edge r _).val = _
    rw [edge_arc,unitInterval.coe_symm_eq,sub_sub_cancel,h]

/-- The interval is exactly the positive chamber for the four marks. -/
def intervalHomeo (r : ℕ) [NeZero r] : I ≃ₜ ↥(chamber 3 r) :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ interval_bijective)
    (edge_continuous.subtype_mk edge_chamber)

theorem segment_homeo (t : I) : segment r t = lifted (intervalHomeo r t).val := rfl

theorem position_of_four {w z d : ℝ} (hw : 0 < w) (hz : w < z) (hd : z < d) :
    ∃ p : Point, 1-u p = w/z ∧ 1-v p = w/d ∧ b p = z/d ∧ a p*b p = (z-w)/(d-w) := by
  have zp := hw.trans hz
  have dp := zp.trans hd
  obtain ⟨p,hx,hy,ha,hb⟩ := realize_interior
    (sub_pos.mpr ((div_lt_one zp).mpr hz))
    (sub_lt_sub_left (div_lt_div_of_pos_left hw zp hd) 1)
    (sub_lt_self _ (div_pos hw dp))
  rw [sub_sub_cancel,sub_sub_cancel] at hb
  have eq : b p = z/d := by rw [hb]; field_simp
  refine ⟨p, by rw [hx,sub_sub_cancel], by rw [hy,sub_sub_cancel],eq,?_⟩
  rw [ha,eq]
  have wd := sub_pos.mpr (hz.trans hd)
  have wd' : 0 < 1-w/d := sub_pos.mpr ((div_lt_one dp).mpr (hz.trans hd))
  field_simp

/-- Normalize any smooth positive configuration. -/
theorem realize_roots (x : {x : Fin 4 → ℝ // StrictMono x}) :
    ∃ p : Point, (stable r p).val = (realRoots r x).toStable := by
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := position_of_four
    (sub_pos.mpr (x.property (show 0 < 1 by decide)))
    (sub_lt_sub_right (x.property (show 1 < 2 by decide)) _)
    (sub_lt_sub_right (x.property (show 2 < 3 by decide)) _)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₄
  refine ⟨p,four_inj (stable r p).property (realRoots_positive x).chamber ?_⟩
  rw [stable_data]
  change data r p = four (realRoots r x).ratio
  unfold four data
  rw [general_ratio _ _ _ _ (by decide) (by decide),general_ratio _ _ _ _ (by decide) (by decide),
    general_ratio _ _ _ _ (by decide) (by decide),general_ratio _ _ _ _ (by decide) (by decide),
    h₁,h₂,h₄,h₃]

theorem compact_poly : IsCompact poly := by
  have h : IsClosed poly :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          ((isClosed_le continuous_snd continuous_const).inter
            (isClosed_le (continuous_fst.add continuous_snd) continuous_const))))
  exact (isCompact_Icc (a:=(0:ℝ)) (b:=2) |>.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2)))
    |>.of_isClosed_subset h (fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2.1,hp.2.2.2.1⟩)

theorem stable_bijective : Function.Bijective (stable r) := by
  have : CompactSpace Point := isCompact_iff_compactSpace.mp compact_poly
  constructor
  · intro p q e
    apply data_inj (r:=r)
    rw [← stable_data,← stable_data,e]
  · intro y
    let f : Point → Stable 4 r := Subtype.val ∘ stable r
    have cl := (isCompact_range (show Continuous f from
      continuous_subtypeVal.comp stable_continuous)).isClosed
    have sub : Roots.toStable '' {u : Roots 4 r | Positive u} ⊆ Set.range f := by
      rintro _ ⟨u,hu,rfl⟩
      obtain ⟨x,rfl⟩ := exists_real hu
      exact realize_roots x
    obtain ⟨p,hp⟩ := cl.closure_subset_iff.mpr sub y.property
    exact ⟨p,Subtype.ext hp⟩

/-- The closed pentagon parametrizes the full positive chamber, including
the exceptional loci of both triple collisions. -/
def pentagonHomeo (r : ℕ) [NeZero r] : Point ≃ₜ Closed r :=
  letI : CompactSpace Point := isCompact_iff_compactSpace.mp compact_poly
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ stable_bijective)
    stable_continuous

theorem polygon_homeo (p : Point) : polygon r p = lifted (pentagonHomeo r p).val := rfl

open RootForms.Refinement

def intervalLift (r : ℕ) [NeZero r] : C(↥(chamber 3 r), Labelled 3 r) :=
  ⟨fun x => Inward.four r ((intervalHomeo r).symm x),by
    simp only [Inward.four_eq]
    exact (segment r).continuous.comp (intervalHomeo r).symm.continuous⟩

def pentagonLift (r : ℕ) [NeZero r] : C(Closed r, Labelled 4 r) :=
  ⟨fun x => Inward.five r ((pentagonHomeo r).symm x),by
    simp only [Inward.five_eq]
    exact (polygon r).continuous.comp (pentagonHomeo r).symm.continuous⟩

theorem lifts_on_closures :
    (∀ x : ↥(chamber 3 r), intervalLift r x = lifted x.val) ∧
    (∀ x : Closed r, pentagonLift r x = lifted x.val) := by
  constructor
  · intro x
    change Inward.four r ((intervalHomeo r).symm x) = _
    rw [Inward.four_eq, segment_homeo, Homeomorph.apply_symm_apply]
  · intro x
    change Inward.five r ((pentagonHomeo r).symm x) = _
    rw [Inward.five_eq, polygon_homeo, Homeomorph.apply_symm_apply]

open LeanK6.PeriodMaps.Family

theorem chamber_correspondence :
    (∀ t : I, intervalLift r (intervalHomeo r t) = (chambers r).chamber t) ∧
    (∀ (i : Fin 5) (t : I), pentagonLift r (pentagonHomeo r ((road i).2.2 t)) =
      (chambers r).pentagon ((road i).2.2 t)) := by
  obtain ⟨h₃, h₄⟩ := lifts_on_closures (r := r)
  constructor
  · intro t
    rw [h₃, ← segment_homeo]
    rfl
  · intro i t
    rw [h₄, ← polygon_homeo]
    exact fill_road i t

/-- Lifted chambers for the descended forms. -/
def filled (r : ℕ) [NeZero r] : ChamberLift (chambers r) where
  seg t := intervalLift r (intervalHomeo r t)
  seg_eq := funext (chamber_correspondence (r := r)).1
  map p := pentagonLift r (pentagonHomeo r p)
  boundary := (chamber_correspondence (r := r)).2

end LeanK6.Divisibility.BoundaryRigidity.RealLift
end
