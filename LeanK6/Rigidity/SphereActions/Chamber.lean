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

public import LeanK6.Rigidity.SphereActions.Whirl
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

set_option autoImplicit false

/-! §4.2. The real chamber: the limits of the spheres with real marks in
increasing order and positive roots. It is connected, and it lifts to the
labelled stable spheres such that the open positive spheres have the
label 1. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

variable {m r : ℕ} [NeZero r]

section Roots

/-- The positive roots of the differences of increasing real marks. -/
def realRoots (r : ℕ) [NeZero r] (x : {x : Fin m → ℝ // StrictMono x}) : Roots m r :=
  Roots.over ⟨fun i => (x.val i : ℂ),fun i j h => x.property.injective (Complex.ofReal_injective h)⟩
    (fun i j => ((|x.val j - x.val i| ^ (1/r : ℝ) : ℝ) : ℂ))
    (fun i j => by rw [abs_sub_comm])
    (fun i => by
      rw [sub_self,abs_zero,Real.zero_rpow (by
        have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
        positivity),Complex.ofReal_zero])
    fun i j h => by
      have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
      rw [← Complex.ofReal_pow,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _),
        one_div_mul_cancel hr,Real.rpow_one,abs_of_pos (sub_pos.mpr (x.property h)),
        Complex.ofReal_sub]

theorem realRoots_w (x : {x : Fin m → ℝ // StrictMono x}) (i j : Fin m) :
    (realRoots r x).w i j = ((|x.val j - x.val i| ^ (1/r : ℝ) : ℝ) : ℂ) := rfl

theorem realRoots_positive (x : {x : Fin m → ℝ // StrictMono x}) : Positive (realRoots r x) := by
  intro i j h
  rw [realRoots_w,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨Real.rpow_pos_of_pos (abs_pos.mpr (sub_pos.mpr (x.property h)).ne') _,rfl⟩

theorem realRoots_continuous : Continuous (realRoots (m := m) r) := by
  refine Roots.continuous_of fun i j => Complex.continuous_ofReal.comp ?_
  have c (i : Fin m) : Continuous fun x : {x : Fin m → ℝ // StrictMono x} => x.val i :=
    (continuous_apply i).comp continuous_subtypeVal
  refine Continuous.rpow_const ((c j).sub (c i)).abs fun x => Or.inr ?_
  positivity

/-- Positive roots are determined by the real marks. -/
theorem exists_real {u : Roots m r} (h : Positive u) :
    ∃ x : {x : Fin m → ℝ // StrictMono x}, realRoots r x = u := by
  have real (i j : Fin m) (hij : i < j) : ∃ t : ℝ, 0 < t ∧ u.w i j = t := by
    obtain ⟨a,b⟩ := h i j hij
    exact ⟨_,a,Complex.ext (Complex.ofReal_re _).symm (b.trans (Complex.ofReal_im _).symm)⟩
  have diff (i j : Fin m) (hij : i < j) : ∃ t : ℝ, 0 < t ∧ u.w i j = t ∧
      (u.conf.val j).re - (u.conf.val i).re = t ^ r := by
    obtain ⟨t,ht,e⟩ := real i j hij
    refine ⟨t,ht,e,?_⟩
    rw [← Complex.sub_re,u.conf_sub hij.le,e,← Complex.ofReal_pow,Complex.ofReal_re]
  let x : {x : Fin m → ℝ // StrictMono x} := ⟨fun i => (u.conf.val i).re,fun i j hij => by
    obtain ⟨t,ht,-,e⟩ := diff i j hij
    have := pow_pos ht r
    linarith⟩
  have key (i j : Fin m) (hij : i < j) : (realRoots r x).w i j = u.w i j := by
    obtain ⟨t,ht,e,d⟩ := diff i j hij
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    rw [realRoots_w]
    change ((|(u.conf.val j).re - (u.conf.val i).re| ^ (1/r : ℝ) : ℝ) : ℂ) = _
    rw [d,abs_of_pos (pow_pos ht r),← Real.rpow_natCast,← Real.rpow_mul ht.le,
      mul_one_div_cancel hr,Real.rpow_one,e]
  refine ⟨x,Roots.ext fun i j => ?_⟩
  rcases lt_trichotomy i j with q | q | q
  · exact key i j q
  · rw [q,Roots.diag,Roots.diag]
  · rw [Roots.symm,key j i q,u.symm]

theorem realRoots_conf (x : {x : Fin m → ℝ // StrictMono x}) (i j : Fin m) :
    (realRoots r x).conf.val j - (realRoots r x).conf.val i = (x.val j : ℂ) - x.val i :=
  Roots.over_conf _ _ _ _ _ i j

/-- The marks of a positive sphere are real and increase. -/
theorem Positive.marks {u : Roots m r} (h : Positive u) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ ∀ i, u.conf.val i = x i := by
  obtain ⟨x,rfl⟩ := exists_real h
  refine ⟨fun i => x.val i - x.val ⟨0,i.pos⟩,fun i j hij => sub_lt_sub_right (x.property hij) _,
    fun i => ?_⟩
  have z : (realRoots r x).conf.val ⟨0,i.pos⟩ = 0 := by
    change (realRoots r x).w ⟨0,_⟩ ⟨0,_⟩ ^ r = 0
    rw [Roots.diag,zero_pow (NeZero.ne r)]
  have e := realRoots_conf (r := r) x ⟨0,i.pos⟩ i
  rw [z,sub_zero] at e
  rw [e,Complex.ofReal_sub]

theorem positive_range : {u : Roots m r | Positive u} = Set.range (realRoots (m := m) r) := by
  ext u
  constructor
  · exact exists_real
  · rintro ⟨x,rfl⟩
    exact realRoots_positive x

theorem increasing_convex : Convex ℝ {x : Fin m → ℝ | StrictMono x} := by
  intro x hx y hy a b ha hb hab i j hij
  have h₁ := hx hij
  have h₂ := hy hij
  change a * x i + b * y i < a * x j + b * y j
  rcases ha.eq_or_lt with e | e
  · have : b = 1 := by linarith
    subst e
    rw [this]
    linarith
  · nlinarith

theorem positive_isConnected : IsConnected {u : Roots m r | Positive u} := by
  rw [positive_range]
  have : PreconnectedSpace {x : Fin m → ℝ // StrictMono x} :=
    Subtype.preconnectedSpace increasing_convex.isPreconnected
  have : Nonempty {x : Fin m → ℝ // StrictMono x} :=
    ⟨⟨fun i => (i.val : ℝ),fun i j h => Nat.cast_lt.mpr h⟩⟩
  have : ConnectedSpace {x : Fin m → ℝ // StrictMono x} := ⟨inferInstance⟩
  exact isConnected_range realRoots_continuous

/-- Positive spheres have the same order of the marks. -/
theorem Positive.cross {u v : Roots m r} (hu : Positive u) (hv : Positive v) :
    cross u.conf v.conf = 1 := by
  rw [Spheres.cross,hu.principal.rank_one,hv.principal.rank_one,inv_one,one_mul,positive_one]

theorem Positive.bars {u v : Roots m r} (hu : Positive u) (hv : Positive v) :
    (bars m r).val u v = 1 := by
  rw [bars_val,hu.cross hv,map_one]

end Roots

section Chamber

variable (m r) in
/-- The limits of the positive spheres. -/
def chamber : Set (Stable m r) := closure (Roots.toStable '' {u : Roots m r | Positive u})

theorem chamber_closed : IsClosed (chamber m r) := isClosed_closure

theorem Positive.chamber {u : Roots m r} (h : Positive u) : u.toStable ∈ chamber m r :=
  subset_closure ⟨u,h,rfl⟩

theorem chamber_connected : IsConnected (chamber m r) :=
  (positive_isConnected.image _ Roots.toStable_continuous.continuousOn).closure

/-- There are positive spheres arbitrarily close to a point of the chamber. -/
theorem chamber_frequently {y : Stable m r} (hy : y ∈ chamber m r) :
    ∃ᶠ u : Roots m r in stalk y, Positive u := by
  intro h
  obtain ⟨V,hV,o,hy'⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
  obtain ⟨_,h₁,u,hu,rfl⟩ := mem_closure_iff.mp hy V o hy'
  exact hV h₁ u rfl hu

theorem chamber_planar {y : Stable m r} (hy : y ∈ chamber m r) : y.val ∈ planar m := by
  have cl : IsClosed {y : Stable m r | y.val ∈ planar m} :=
    planar_closed.preimage continuous_subtypeVal
  refine cl.closure_subset_iff.mpr ?_ hy
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨x,rfl⟩ := exists_real hu
  have mono {a b c d : Fin m} (hac : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
      ‖(realRoots r x).w a b‖ ≤ ‖(realRoots r x).w c d‖ := by
    have m₁ := x.property.monotone hac
    have m₂ := x.property.monotone hab
    have m₃ := x.property.monotone hbd
    rw [realRoots_w,realRoots_w,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith
  have bound {a b c d : Fin m} (hac : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
      ‖(realRoots r x).w a b / (realRoots r x).w c d‖ ≤ m := by
    have one : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr a.pos
    rw [norm_div]
    rcases (norm_nonneg ((realRoots r x).w c d)).eq_or_lt with e | e
    · rw [← e,div_zero]
      linarith
    · exact ((div_le_one e).mpr (mono hac hab hbd)).trans one
  intro i k j hk hj
  refine ⟨⟨_,mem_closedBall_zero_iff.mpr (bound le_rfl hk hj),rfl⟩,
    ⟨_,mem_closedBall_zero_iff.mpr ?_,rfl⟩⟩
  rw [(realRoots r x).symm j k,(realRoots r x).symm j i]
  exact bound hk hj le_rfl

/-- The labels are 1 at the positive spheres. -/
def Patch.Unital (q : Patch m r) : Prop := ∀ u, u.toStable ∈ q.V → Positive u → q.f u = 1

/-- Near a point of the chamber there are labels which are 1 at the positive spheres. -/
theorem exists_unital {y : Stable m r} (hy : y ∈ chamber m r) {N : Set (Stable m r)}
    (hN : N ∈ 𝓝 y) : ∃ q : Patch m r, y ∈ q.V ∧ q.V ⊆ N ∧ q.Unital := by
  match m, y, hy, N, hN with
  | n+2, y, hy, N, hN =>
    obtain ⟨c,hc⟩ := exists_frame (proper_of_planar (chamber_planar hy))
    obtain ⟨B,h₁,h₂⟩ := exists_box hc hN
    obtain ⟨f,hf⟩ := B.exists_flat
    have fr := chamber_frequently hy
    have t₀ (k : Fin n) : 0 ≤ (c.coord y.val (c.peak.succAbove k)).re ∧
        (c.coord y.val (c.peak.succAbove k)).im = 0 := by
      have ct : Tendsto (fun u : Roots (n+2) r => c.coord u.toStable.val (c.peak.succAbove k))
          (stalk y) (𝓝 (c.coord y.val (c.peak.succAbove k))) :=
        ((continuousAt_pi.mp (Frame.coord_continuousAt hc) _).tendsto).comp
          (tendsto_comap (f := Roots.toStable))
      have cl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} :=
        (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq Complex.continuous_im continuous_const)
      refine cl.mem_of_frequently_of_tendsto (fr.mono fun u hu => ?_) ct
      obtain ⟨x,hx,e⟩ := Box.positive_coord (c := c) hu k
      rw [e]
      exact ⟨hx.le,rfl⟩
    have conn := B.positive_connected t₀
    obtain ⟨u₀,p₀,v₀⟩ := (fr.and_eventually (stalk_mem (B.V_open.mem_nhds h₁))).exists
    obtain ⟨q,e,e₀⟩ := patch_of_flat B.V_open hf B.open_connected v₀ (x := 1)
      ⟨1,map_one _,by rw [inv_one,one_smul]; exact p₀.principal⟩
    refine ⟨q,e ▸ h₁,e ▸ h₂,fun u hu hp => ?_⟩
    rw [e] at hu
    rw [← e₀]
    refine (conn.induction₂ (fun u v => q.f v = q.f u) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b.trans a) (fun _ _ _ _ => Eq.symm) ⟨v₀,p₀⟩ ⟨hu,hp⟩)
    have near := q.flat x (by rw [Set.mem_preimage,e]; exact hx.1)
    filter_upwards [nhdsWithin_le_nhds near,self_mem_nhdsWithin] with v hv hv'
    rw [hv,Positive.bars hx.2 hv'.2,mul_one]
  | 0, y, hy, N, hN => exact small (by omega) y hN
  | 1, y, hy, N, hN => exact small le_rfl y hN
where
  small {m : ℕ} (h : m ≤ 1) (y : Stable m r) {N : Set (Stable m r)} (hN : N ∈ 𝓝 y) :
      ∃ q : Patch m r, y ∈ q.V ∧ q.V ⊆ N ∧ q.Unital := by
    have := roots_subsingleton (r := r) h
    obtain ⟨V,hV,o,hy⟩ := mem_nhds_iff.mp hN
    refine ⟨⟨V,fun _ => 1,o,fun v _ => Eventually.of_forall fun w => ?_,fun v _ =>
      ⟨1,map_one _,fun i j hij => ?_⟩⟩,hy,hV,fun _ _ _ => rfl⟩
    · rw [Subsingleton.elim w v,(bars m r).self v,mul_one]
    · have := i.isLt
      have := j.isLt
      have : i.val < j.val := hij
      omega

/-- The chamber in the space of labelled stable spheres. -/
def lifted (y : Stable m r) : Labelled m r :=
  if h : y ∈ chamber m r then Labelled.point y (exists_unital h univ_mem).choose else
    Labelled.point y ((sheets m r).indexAt y)

theorem lifted_proj (y : Stable m r) : (lifted y).proj = y := by
  unfold lifted
  split_ifs <;> rfl

theorem lifted_eq {y : Stable m r} (hy : y ∈ chamber m r) {q : Patch m r} (h : y ∈ q.V)
    (hq : q.Unital) : lifted y = Labelled.point y q := by
  unfold lifted
  rw [dite_eq_left hy]
  obtain ⟨h₁,-,h₂⟩ := (exists_unital hy univ_mem).choose_spec
  refine Labelled.point_eq h₁ h (((chamber_frequently hy).and_eventually ((stalk_mem
    ((Patch.opens _).mem_nhds h₁)).and (stalk_mem (q.opens.mem_nhds h)))).mono ?_)
  rintro u ⟨a,b,c⟩
  rw [h₂ u b a,hq u c a]

theorem lifted_continuousOn : ContinuousOn (lifted (m := m) (r := r)) (chamber m r) := by
  intro y hy
  obtain ⟨q,h₁,-,h₂⟩ := exists_unital hy univ_mem
  have c : ContinuousAt (fun y' => Labelled.point y' q) y := by
    refine Labelled.continuousAt_of continuousAt_id q h₁ ?_
    filter_upwards [q.opens.mem_nhds h₁] with y' h
    exact Labelled.patch_point h
  refine c.continuousWithinAt.congr_of_eventuallyEq ?_ (lifted_eq hy h₁ h₂)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (q.opens.mem_nhds h₁)] with y' a b
  exact lifted_eq a b h₂

/-- The labelled configuration of a positive sphere. -/
def Positive.univ {u : Roots m r} (h : Positive u) : Univ m := Univ.mk u.conf 1 (by
  rw [map_one,h.principal.rank_one])

theorem Positive.univ_label {u : Roots m r} (h : Positive u) : h.univ.label = 1 := Univ.label_mk _

theorem Positive.univ_roots {u : Roots m r} (h : Positive u) : h.univ.roots r = u :=
  Univ.roots_eq _ (by rw [h.univ_label,inv_one,one_smul]; exact h.principal) fun _ _ => rfl

theorem Positive.lifted {u : Roots m r} (h : Positive u) :
    lifted u.toStable = Labelled.param r h.univ := by
  refine (Labelled.param_eq ?_ ?_).symm
  · rw [lifted_proj,h.univ_roots]
  · obtain ⟨q,h₁,-,h₂⟩ := exists_unital h.chamber univ_mem
    rw [h.univ_roots,h.univ_label,map_one,lifted_eq h.chamber h₁ h₂]
    exact (stalk_self (Labelled.patch_point h₁)).trans (h₂ u h₁ h)

end Chamber

end LeanK6.PeriodMaps.Spheres
end
