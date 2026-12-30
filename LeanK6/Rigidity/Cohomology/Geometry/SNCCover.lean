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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Topology.Maps.Basic
public import LeanK6.Rigidity.Cohomology.Geometry.GeoCover

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The complex power map is an open quotient by the finite group of
roots of unity, including the branch point. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Metric Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

abbrev Root (r : ℕ) := rootsOfUnity r ℂ

variable (r : ℕ) [NeZero r]

theorem root_power (g : Root r) : g.val.val ^ r = 1 :=
  (mem_rootsOfUnity' r g.val).mp g.property

theorem root_norm (g : Root r) : ‖g.val.val‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne r)).mp
  rw [←norm_pow,root_power,norm_one,one_pow]

theorem complex_power_onto : Function.Surjective (fun z : ℂ => z ^ r) :=
  fun x => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos r)

theorem complex_power_orbit (x y : ℂ) : x ^ r = y ^ r ↔ ∃ g : Root r, g.val.val * x = y := by
  constructor
  · intro e
    by_cases h : x = 0
    · have yy : y = 0 := by
        by_contra ny
        exact pow_ne_zero _ ny (by rw [←e,h,zero_pow (NeZero.ne r)])
      exact ⟨1,by simp [h,yy]⟩
    · have he : (y / x) ^ r = 1 := by rw [div_pow,←e,div_self (pow_ne_zero _ h)]
      let g : Root r := rootsOfUnity.mkOfPowEq (y / x) he
      exact ⟨g,div_mul_cancel₀ _ h⟩
  · rintro ⟨g,rfl⟩
    rw [mul_pow,root_power,one_mul]

def spin (g : Root r) : ℂ ≃ₜ ℂ where
  toFun x := g.val.val * x
  invFun x := (g⁻¹).val.val * x
  left_inv x := by change (↑g.val⁻¹ : ℂ) * ((g.val : ℂ) * x) = x; simp
  right_inv x := by change (g.val : ℂ) * ((↑g.val⁻¹ : ℂ) * x) = x; simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem complex_power_closed : IsClosedMap (fun z : ℂ => z ^ r) := by
  intro S hs
  rw [←isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let R := ‖y‖ + 1
  let C := Metric.closedBall (0:ℂ) R ∩ S
  have hc : IsCompact C := (isCompact_closedBall _ _).inter_right hs
  have hci : IsClosed ((fun z : ℂ => z ^ r) '' C) := (hc.image (continuous_id.pow r)).isClosed
  have hn : y ∈ ((fun z : ℂ => z ^ r) '' C)ᶜ := by
    rintro ⟨z,hz,rfl⟩
    exact hy ⟨z,hz.2,rfl⟩
  apply Filter.mem_of_superset
    (Filter.inter_mem (Metric.ball_mem_nhds y zero_lt_one) (hci.isOpen_compl.mem_nhds hn))
  rintro _ ⟨h,hn⟩ ⟨z,hz,rfl⟩
  apply hn
  refine ⟨z,⟨?_,hz⟩,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! az
  have onez : 1 ≤ ‖z‖ := by have hy := norm_nonneg y; dsimp [R] at az; linarith
  have hzpow : ‖z‖ ≤ ‖z ^ r‖ := calc
    _ = ‖z‖ ^ 1 := (pow_one _).symm
    _ ≤ ‖z‖ ^ r := pow_le_pow_right₀ onez (Nat.one_le_iff_ne_zero.mpr (NeZero.ne r))
    _ = _ := (norm_pow _ _).symm
  have hd : ‖z ^ r - y‖ < 1 := by simpa only [dist_eq_norm] using! (Metric.mem_ball.mp h)
  have tr := norm_add_le (z ^ r - y) y
  rw [sub_add_cancel] at tr
  dsimp [R] at az
  linarith

theorem complex_power_quotient : IsQuotientMap (fun z : ℂ => z ^ r) :=
  (complex_power_closed r).isQuotientMap (continuous_id.pow r) (complex_power_onto r)

theorem complex_power_open : IsOpenMap (fun z : ℂ => z ^ r) := by
  let f := fun z : ℂ => z ^ r
  intro U hu
  rw [← (complex_power_quotient r).isOpen_preimage]
  have e : f ⁻¹' (f '' U) = ⋃ g : Root r, spin r g '' U := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨g,hg⟩ := (complex_power_orbit r x y).mp h
      exact ⟨g,x,hx,hg⟩
    · rintro ⟨g,x,hx,hg⟩
      exact ⟨x,hx,(complex_power_orbit r x y).mpr ⟨g,hg⟩⟩
  rw [show (fun z:ℂ => z^r) ⁻¹' ((fun z:ℂ => z^r) '' U) = _ from e]
  exact isOpen_iUnion fun g => (spin r g).isOpenMap _ hu

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-! On the ramification locus the coordinatewise power map is a
quotient by root-of-unity orbits. Off the coordinate hyperplanes its
finite action is free, so the quotient is a covering. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set Metric Filter Topology
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false

def window (punctured : Bool) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ (punctured = true → z ≠ 0)}

abbrev Piece (punctured : Bool) := ↥(window punctured)
abbrev Disk := Piece false
abbrev Hole := Piece true
abbrev Poly (J : Type*) (punctured : Bool) := J → Piece punctured
abbrev Labels (J : Type*) (r : ℕ) := J → Root r

theorem window_open (b : Bool) : IsOpen (window b) := by
  cases b
  · convert (Metric.isOpen_ball (x:=(0:ℂ)) (ε:=1)) using 1
    ext z
    simp [window,Metric.mem_ball,dist_zero_right]
  · convert (Metric.isOpen_ball (x:=(0:ℂ)) (ε:=1)).inter (show IsClosed ({0}:Set ℂ) from isClosed_singleton).isOpen_compl using 1
    ext z
    simp [window,Metric.mem_ball,dist_zero_right]

variable (r : ℕ) [NeZero r]

theorem window_power_iff (b : Bool) (z : ℂ) : z^r ∈ window b ↔ z ∈ window b := by
  simp only [window,Set.mem_setOf_eq,norm_pow,pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne r),
    pow_ne_zero_iff (NeZero.ne r)]

theorem window_spin_iff (b : Bool) (g : Root r) (z : ℂ) :
    g.val.val * z ∈ window b ↔ z ∈ window b := by
  simp [window,root_norm,g.val.ne_zero]

def power (b : Bool) (z : Piece b) : Piece b :=
  ⟨z.val ^ r,(window_power_iff r b _).mpr z.property⟩

theorem power_continuous (b : Bool) : Continuous (power r b) :=
  (continuous_subtype_val.pow r).subtype_mk _

theorem power_onto (b : Bool) : Function.Surjective (power r b) := by
  intro z
  obtain ⟨w,hw⟩ := complex_power_onto r z.val
  have h : w^r ∈ window b := by
    rw [show w^r = z.val from hw]
    exact z.property
  exact ⟨⟨w,(window_power_iff r b w).mp h⟩,Subtype.ext hw⟩

theorem power_open (b : Bool) : IsOpenMap (power r b) := by
  have h := (complex_power_open r).comp (window_open b).isOpenMap_subtype_val
  exact h.codRestrict _

def move (b : Bool) (g : Root r) : Piece b ≃ₜ Piece b where
  toFun z := ⟨spin r g z.val,(window_spin_iff r b g _).mpr z.property⟩
  invFun z := ⟨spin r g⁻¹ z.val,(window_spin_iff r b g⁻¹ _).mpr z.property⟩
  left_inv z := Subtype.ext ((spin r g).left_inv z.val)
  right_inv z := Subtype.ext ((spin r g).right_inv z.val)
  continuous_toFun := ((spin r g).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((spin r g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

theorem power_orbit (b : Bool) (x y : Piece b) :
    power r b x = power r b y ↔ ∃g : Root r, move r b g x = y := by
  constructor
  · intro e
    obtain ⟨g,h⟩ := (complex_power_orbit r x.val y.val).mp (congrArg Subtype.val e)
    exact ⟨g,Subtype.ext h⟩
  · rintro ⟨g,e⟩
    exact Subtype.ext ((complex_power_orbit r x.val y.val).mpr ⟨g,congrArg Subtype.val e⟩)

theorem move_free (g : Root r) (x : Hole) (e : move r true g x = x) : g = 1 := by
  have e' : g.val.val * x.val = 1 * x.val := (congrArg Subtype.val e).trans (one_mul _).symm
  exact rootsOfUnity.coe_injective (mul_right_cancel₀ (x.property.2 rfl) e')

variable (J : Type*)

def coveringMap (b : Bool) : Poly J b → Poly J b := Pi.map (fun _ => power r b)

def polyMove (b : Bool) (g : Labels J r) : Poly J b ≃ₜ Poly J b :=
  Homeomorph.piCongrRight (fun i => move r b (g i))

theorem polyMap_continuous (b : Bool) : Continuous (coveringMap r J b) :=
  Continuous.piMap fun _ => power_continuous r b

theorem polyMap_onto (b : Bool) : Function.Surjective (coveringMap r J b) := by
  intro y
  choose x hx using fun i => power_onto r b (y i)
  exact ⟨x,funext hx⟩

theorem polyMap_open (b : Bool) : IsOpenMap (coveringMap r J b) :=
  IsOpenMap.piMap (fun _ => power_open r b) (.of_forall fun _ => power_onto r b)

theorem polyMap_quotient (b : Bool) : IsQuotientMap (coveringMap r J b) :=
  (polyMap_open r J b).isQuotientMap (polyMap_continuous r J b) (polyMap_onto r J b)

theorem polyMap_orbit (b : Bool) (x y : Poly J b) :
    coveringMap r J b x = coveringMap r J b y ↔ ∃g : Labels J r, polyMove r J b g x = y := by
  classical
  constructor
  · intro e
    choose g h using fun i => (power_orbit r b (x i) (y i)).mp (congrFun e i)
    exact ⟨g,funext h⟩
  · rintro ⟨g,e⟩
    exact funext fun i => (power_orbit r b (x i) (y i)).mpr ⟨g i,congrFun e i⟩

def deck : Deck (coveringMap r J true) (Labels J r) where
  onto := polyMap_onto r J true
  cont := polyMap_continuous r J true
  op := polyMap_open r J true
  move := polyMove r J true
  mul g h z := by
    funext i
    apply Subtype.ext
    change (g i).val.val * (h i).val.val * (z i).val = (h i).val.val * ((g i).val.val * (z i).val)
    rw [mul_left_comm, mul_assoc]
  one z := by
    funext i
    change move r true 1 (z i) = z i
    apply Subtype.ext
    change 1 * (z i).val = _
    exact one_mul _
  free g x e := funext fun i => move_free r (g i) (x i) (congrFun e i)
  orbit := polyMap_orbit r J true

theorem punctured_covering [Finite J] : IsCoveringMap (coveringMap r J true) := (deck r J).covering

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
