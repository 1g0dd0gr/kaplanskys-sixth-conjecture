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

public import LeanK6.Rigidity.Cohomology.Sphere.NormalizedAffine

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

structure Fractional where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

namespace Fractional
def det (M : Fractional) := M.a*M.d - M.b*M.c
def den (M : Fractional) (x : ℂ) := M.c*x + M.d
def point (M : Fractional) (x : ℂ) := (M.a*x + M.b) / M.den x
def slope (M : Fractional) (x : ℂ) := M.det / M.den x ^ 2

theorem difference (M : Fractional) (x y : ℂ) (hx : M.den x ≠ 0) (hy : M.den y ≠ 0) :
    M.point x - M.point y = M.det * (x-y) / (M.den x * M.den y) := by
  unfold point
  field_simp [hx,hy]
  unfold det den
  ring

end Fractional

def cross (a b c u : ℂ) : ℂ := ((c-a)*(u-b))/((c-b)*(u-a))
def frameScale (a b c : ℂ) : ℂ := ((c-a)*(a-b))/(c-b)

theorem normalized_cross {n : ℕ} (x : Ordered (n+3)) (i : Fin (n+2)) :
    normalized x i = cross (atInfinity x) (atZero x) (atOne x) (x.1.val i.succ) := by
  unfold normalized scaleOf poleOf cross
  field_simp [raw_succ_ne x i,sub_ne_zero.mpr (raw_distinct x).2.1]
  ring

theorem scaleOf_frameScale {n : ℕ} (x : Ordered (n+3)) :
    scaleOf x = frameScale (atInfinity x) (atZero x) (atOne x) := by
  unfold scaleOf poleOf frameScale
  ring

theorem Fractional.cross (M : Fractional) (a b c u : ℂ) (ha : M.den a ≠ 0)
    (hb : M.den b ≠ 0) (hc : M.den c ≠ 0) (hu : M.den u ≠ 0)
    (hM : M.det ≠ 0) (hcb : c-b ≠ 0) (hua : u-a ≠ 0) :
    SphericalChart.cross (M.point a) (M.point b) (M.point c) (M.point u) =
      SphericalChart.cross a b c u := by
  unfold SphericalChart.cross
  rw [M.difference c a hc ha,M.difference u b hu hb,M.difference c b hc hb,M.difference u a hu ha]
  field_simp [ha,hb,hc,hu,hM,hcb,hua]

theorem Fractional.frameScale (M : Fractional) (a b c : ℂ) (ha : M.den a ≠ 0)
    (hb : M.den b ≠ 0) (hc : M.den c ≠ 0) (hM : M.det ≠ 0) (hcb : c-b ≠ 0) :
    SphericalChart.frameScale (M.point a) (M.point b) (M.point c) =
      M.slope a * SphericalChart.frameScale a b c := by
  unfold SphericalChart.frameScale Fractional.slope
  rw [M.difference c a hc ha,M.difference a b ha hb,M.difference c b hc hb]
  field_simp [ha,hb,hc,hM,hcb]

def AffineMatch {n : ℕ} (M : Fractional) (x y : Ordered (n+3)) : Prop :=
  M.det ≠ 0 ∧ (∀ i, M.den (x.1.val i) ≠ 0) ∧
  (∀ i, y.1.val i = M.point (x.1.val i)) ∧
  (∀ i, (y.2 i).val = M.slope (x.1.val i) * (x.2 i).val)

theorem normFrame_formula {n : ℕ} (x : Ordered (n+3)) (i : Fin (n+2)) :
    (normFrame x i.succ).val =
      (x.2 i.succ).val * (-(scaleOf x) / (x.1.val i.succ - atInfinity x)^2) := by
  change (x.2 i.succ).val * (-(normalized x i - poleOf x)^2 / scaleOf x) = _
  rw [normalized,add_sub_cancel_left]
  field_simp [scale_ne x,raw_succ_ne x i]

theorem AffineMatch.norm_eq {n : ℕ} {M : Fractional} {x y : Ordered (n+3)}
    (h : AffineMatch M x y) : norm x = norm y := by
  obtain ⟨hM,hd,hp,ht⟩ := h
  have h0 : atInfinity y = M.point (atInfinity x) := hp 0
  have h1 : atZero y = M.point (atZero x) := hp (0 : Fin (n+2)).succ
  have h2 : atOne y = M.point (atOne x) := hp (1 : Fin (n+2)).succ
  have hsc : scaleOf y = M.slope (atInfinity x) * scaleOf x := by
    rw [scaleOf_frameScale,scaleOf_frameScale,h0,h1,h2]
    exact M.frameScale _ _ _ (hd 0) (hd _) (hd _) hM (sub_ne_zero.mpr (raw_distinct x).2.1)
  apply Prod.ext
  · apply Subtype.ext
    funext i
    change normalized x i = normalized y i
    rw [normalized_cross,normalized_cross,h0,h1,h2,hp]
    exact (M.cross _ _ _ _ (hd 0) (hd _) (hd _) (hd _) hM
      (sub_ne_zero.mpr (raw_distinct x).2.1) (raw_succ_ne x i)).symm
  · funext i
    apply Subtype.ext
    induction i using Fin.cases with
    | zero =>
      change (x.2 0).val / scaleOf x = (y.2 0).val / scaleOf y
      rw [ht,hsc]
      have hd0 : M.den (atInfinity x) ≠ 0 := hd 0
      have hs : M.slope (atInfinity x) ≠ 0 := div_ne_zero hM (pow_ne_zero _ hd0)
      change _ = (M.slope (atInfinity x) * (x.2 0).val) / (M.slope (atInfinity x) * scaleOf x)
      field_simp [scale_ne x,hs]
    | succ i =>
      change (normFrame x i.succ).val = (normFrame y i.succ).val
      rw [normFrame_formula,normFrame_formula,ht,hsc,hp,h0,
        M.difference (x.1.val i.succ) (atInfinity x) (hd i.succ) (hd 0)]
      unfold Fractional.slope
      have d0 : M.den (atInfinity x) ≠ 0 := hd 0
      have di := hd i.succ
      field_simp [d0,di,hM,raw_succ_ne x i]

section Transition

def Fractional.between (a b p A B q : ℂ) : Fractional :=
  ⟨A*(p-q)+B, A*(b-(p-q)*a)-B*a, p-q, b-(p-q)*a⟩

theorem Fractional.between_det (a b p A B q : ℂ) :
    (Fractional.between a b p A B q).det = b*B := by
  unfold Fractional.det Fractional.between
  ring

theorem Fractional.between_den_origin (a b p A B q : ℂ) :
    (Fractional.between a b p A B q).den a = b := by
  unfold Fractional.den Fractional.between
  ring

theorem Fractional.between_den_finite (a b p A B q z : ℂ) (hp : z-p ≠ 0) :
    (Fractional.between a b p A B q).den (a+b/(z-p)) = b*(z-q)/(z-p) := by
  unfold Fractional.den Fractional.between
  field_simp [hp]
  ring

theorem Fractional.between_origin (a b p A B q : ℂ) (hb : b ≠ 0) :
    (Fractional.between a b p A B q).point a = A := by
  unfold Fractional.point
  rw [Fractional.between_den_origin]
  unfold Fractional.between
  field_simp [hb]
  ring

theorem Fractional.between_finite (a b p A B q z : ℂ) (hb : b ≠ 0)
    (hp : z-p ≠ 0) (hq : z-q ≠ 0) :
    (Fractional.between a b p A B q).point (a+b/(z-p)) = A+B/(z-q) := by
  unfold Fractional.point
  rw [Fractional.between_den_finite _ _ _ _ _ _ _ hp]
  unfold Fractional.between
  field_simp [hb,hp,hq]
  ring

theorem Fractional.between_slope_origin (a b p A B q : ℂ) (hb : b ≠ 0) :
    (Fractional.between a b p A B q).slope a * b = B := by
  unfold Fractional.slope
  rw [Fractional.between_det,Fractional.between_den_origin]
  field_simp [hb]

theorem Fractional.between_slope_finite (a b p A B q z : ℂ) (hb : b ≠ 0)
    (hp : z-p ≠ 0) (hq : z-q ≠ 0) (t : ℂ) :
    (Fractional.between a b p A B q).slope (a+b/(z-p)) * (t * (-b/(z-p)^2)) =
      t * (-B/(z-q)^2) := by
  unfold Fractional.slope
  rw [Fractional.between_det,Fractional.between_den_finite _ _ _ _ _ _ _ hp]
  field_simp [hb,hp,hq]

variable {n : ℕ}

theorem match_fibre {f : F n} (u v : Fibre f) :
    ∃ M, AffineMatch M (fibreCover f u) (fibreCover f v) := by
  let M := Fractional.between u.2.1 u.2.2.val u.1.val v.2.1 v.2.2.val v.1.val
  have hz (i : Fin (n+2)) : f.1.val i-u.1.val ≠ 0 :=
    sub_ne_zero.mpr (choose_pole u.1 i).symm
  have hw (i : Fin (n+2)) : f.1.val i-v.1.val ≠ 0 :=
    sub_ne_zero.mpr (choose_pole v.1 i).symm
  refine ⟨M,?_,?_,?_,?_⟩
  · change (Fractional.between _ _ _ _ _ _).det ≠ 0
    rw [Fractional.between_det]
    exact mul_ne_zero u.2.2.property v.2.2.property
  · intro i
    induction i using Fin.cases with
    | zero =>
      change (Fractional.between _ _ _ _ _ _).den u.2.1 ≠ 0
      rw [Fractional.between_den_origin]
      exact u.2.2.property
    | succ i =>
      change (Fractional.between _ _ _ _ _ _).den (u.2.1+u.2.2.val/(f.1.val i-u.1.val)) ≠ 0
      rw [Fractional.between_den_finite _ _ _ _ _ _ _ (hz i)]
      exact div_ne_zero (mul_ne_zero u.2.2.property (hw i)) (hz i)
  · intro i
    induction i using Fin.cases with
    | zero =>
      exact (Fractional.between_origin _ _ _ _ _ _ u.2.2.property).symm
    | succ i =>
      exact (Fractional.between_finite _ _ _ _ _ _ _ u.2.2.property (hz i) (hw i)).symm
  · intro i
    induction i using Fin.cases with
    | zero =>
      change v.2.2.val * (f.2 0).val = M.slope u.2.1 * (u.2.2.val * (f.2 0).val)
      rw [←mul_assoc]
      have e : M.slope u.2.1 * u.2.2.val = v.2.2.val :=
        Fractional.between_slope_origin _ _ _ _ _ _ u.2.2.property
      rw [e]
    | succ i =>
      exact (Fractional.between_slope_finite _ _ _ _ _ _ _ u.2.2.property (hz i) (hw i)
        (f.2 i.succ).val).symm

theorem norm_eq_iff {x y : Ordered (n+3)} :
    norm x = norm y ↔ ∃ M, AffineMatch M x y := by
  constructor
  · intro e
    have ex : x ∈ normalize n ⁻¹' {norm x} := rfl
    have ey : y ∈ normalize n ⁻¹' {norm x} := e.symm
    rw [←fibreCover_image] at ex ey
    obtain ⟨u,_,hu⟩ := ex
    obtain ⟨v,_,hv⟩ := ey
    obtain ⟨M,hM⟩ := match_fibre u v
    exact ⟨M,hu ▸ hv ▸ hM⟩
  · rintro ⟨M,h⟩
    exact h.norm_eq

end Transition


section Action
variable {n : ℕ}

theorem AffineMatch.relabel {M : Fractional} {x y : Ordered (n+3)}
    (h : AffineMatch M x y) (g : Geo.Perm (n+3)) :
    AffineMatch M (FramedLifts.relabel g x) (FramedLifts.relabel g y) :=
  ⟨h.1,fun i => h.2.1 (g i),fun i => h.2.2.1 (g i),fun i => h.2.2.2 (g i)⟩

theorem norm_relabel_eq {x y : Ordered (n+3)} (h : norm x = norm y)
    (g : Geo.Perm (n+3)) : norm (FramedLifts.relabel g x) = norm (FramedLifts.relabel g y) := by
  obtain ⟨M,e⟩ := norm_eq_iff.mp h
  exact (e.relabel g).norm_eq

def liftAffine (f : F n) : Ordered (n+3) := (normalize_surj f).choose

theorem norm_liftAffine (f : F n) : norm (liftAffine f) = f :=
  (normalize_surj f).choose_spec

def move (g : Geo.Perm (n+3)) (f : F n) : F n :=
  norm (FramedLifts.relabel g (liftAffine f))

theorem move_norm (g : Geo.Perm (n+3)) (x : Ordered (n+3)) :
    move g (norm x) = norm (FramedLifts.relabel g x) :=
  norm_relabel_eq (norm_liftAffine (norm x)) g

theorem move_one (f : F n) : move 1 f = f := by
  obtain ⟨x,h⟩ := normalize_surj f
  change norm x = f at h
  rw [←h,move_norm]
  rfl

theorem move_mul (g h : Geo.Perm (n+3)) (f : F n) :
    move (g*h) f = move h (move g f) := by
  obtain ⟨x,hx⟩ := normalize_surj f
  change norm x = f at hx
  rw [←hx,move_norm,move_norm,move_norm]
  rfl

theorem move_cont (g : Geo.Perm (n+3)) : Continuous (move g) := by
  apply normalize_quotient.continuous_iff.mpr
  have e : move g ∘ normalize n = norm ∘ FramedLifts.relabel g := funext (move_norm g)
  rw [e]
  exact norm_cont.comp (FramedLifts.relabel g).continuous

def moveHomeo (g : Geo.Perm (n+3)) : F n ≃ₜ F n where
  toFun := move g
  invFun := move g⁻¹
  left_inv f := by rw [←move_mul,mul_inv_cancel,move_one]
  right_inv f := by rw [←move_mul,inv_mul_cancel,move_one]
  continuous_toFun := move_cont g
  continuous_invFun := move_cont g⁻¹

variable (H : Subgroup (Geo.Perm (n+3)))

def sphericalAction : Endpoint.Action H (F n) where
  move g := moveHomeo g.val
  mul g h f := move_mul g.val h.val f
  one f := move_one f

def affineAction : Endpoint.Action H (Ordered (n+3)) where
  move g := FramedLifts.relabel g.val
  mul _ _ _ := rfl
  one _ := rfl

theorem affineAction_free (g : H) (x : Ordered (n+3)) :
    (affineAction H).move g x = x → g = 1 :=
  fun h => Subtype.ext (Geo.permute_free g.val x.1 (congrArg Prod.fst h))

theorem normalize_equivariant (g : H) (x : Ordered (n+3)) :
    normalize n ((affineAction H).move g x) = (sphericalAction H).move g (normalize n x) :=
  (move_norm g.val x).symm

def spherePush (x : Ordered (n+3)) (y : Special.SL (Fin (n+3))) :=
  Special.pushDeck H ((affineAction H).deck (affineAction_free H)) (sphericalAction H)
    (normalize n) (normalize_equivariant H) x y

theorem spherePush_surj (x : Ordered (n+3)) (y : Special.SL (Fin (n+3))) :
    Function.Surjective (spherePush H x y) := by
  apply Special.pushDeck_surjective
  intro g b
  exact Special.joined_lift (normalize n) fibres unbased b x ((affineAction H).move g x)
    rfl (normalize_equivariant H g x).symm

end Action


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
