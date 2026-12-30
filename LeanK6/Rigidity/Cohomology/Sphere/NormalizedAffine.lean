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

public import LeanK6.Rigidity.Cohomology.Sphere.SpecialPathFill

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk.FramedLifts Geo.Latitude
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false

abbrev Marks (n : ℕ) :=
  {z : Fin (n+2) → ℂ // Function.Injective z ∧ z 0 = 0 ∧ z 1 = 1}
abbrev F (n : ℕ) := Marks n × Frames (n+3)
abbrev Pole (n : ℕ) := {q : F n × ℂ // ∀ i, q.2 ≠ q.1.1.val i}
abbrev Params (n : ℕ) := Pole n × ℂ × Needle

def atInfinity {n : ℕ} (x : Ordered (n+3)) : ℂ := x.1.val 0
def atZero {n : ℕ} (x : Ordered (n+3)) : ℂ := x.1.val ((0 : Fin (n+2)).succ)
def atOne {n : ℕ} (x : Ordered (n+3)) : ℂ := x.1.val ((1 : Fin (n+2)).succ)

theorem mark_ne {m : ℕ} (x : Conf m) {i j : Fin m} (h : i ≠ j) : x.val i ≠ x.val j :=
  fun e => h (x.property e)

theorem raw_distinct {n : ℕ} (x : Ordered (n+3)) :
    atOne x ≠ atInfinity x ∧ atOne x ≠ atZero x ∧ atInfinity x ≠ atZero x := by
  exact ⟨mark_ne x.1 (Fin.succ_ne_zero _),mark_ne x.1 (fun h => Nat.one_ne_zero (congrArg Fin.val (Fin.succ_injective _ h))),mark_ne x.1 (Ne.symm (Fin.succ_ne_zero _))⟩

def poleOf {n : ℕ} (x : Ordered (n+3)) : ℂ :=
  (atOne x - atInfinity x) / (atOne x - atZero x)

def scaleOf {n : ℕ} (x : Ordered (n+3)) : ℂ := poleOf x * (atInfinity x - atZero x)

theorem scale_ne {n : ℕ} (x : Ordered (n+3)) : scaleOf x ≠ 0 :=
  mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (raw_distinct x).1)
    (sub_ne_zero.mpr (raw_distinct x).2.1)) (sub_ne_zero.mpr (raw_distinct x).2.2)

def normalized {n : ℕ} (x : Ordered (n+3)) (i : Fin (n+2)) : ℂ :=
  poleOf x + scaleOf x / (x.1.val i.succ - atInfinity x)

theorem raw_succ_ne {n : ℕ} (x : Ordered (n+3)) (i : Fin (n+2)) :
    x.1.val i.succ - atInfinity x ≠ 0 :=
  sub_ne_zero.mpr (mark_ne x.1 (Fin.succ_ne_zero i))

theorem normalized_ne_pole {n : ℕ} (x : Ordered (n+3)) (i : Fin (n+2)) :
    poleOf x ≠ normalized x i := by
  intro e
  have h : scaleOf x / (x.1.val i.succ - atInfinity x) ≠ 0 :=
    div_ne_zero (scale_ne x) (raw_succ_ne x i)
  exact h (add_right_inj (a:=poleOf x) |>.mp (by simpa only [normalized,add_zero] using! e.symm))

theorem normalized_inj {n : ℕ} (x : Ordered (n+3)) :
    Function.Injective (normalized x) := by
  intro i j h
  apply Fin.succ_injective _
  apply x.1.property
  have e : scaleOf x / (x.1.val i.succ - atInfinity x) =
      scaleOf x / (x.1.val j.succ - atInfinity x) := add_left_cancel h
  rw [div_eq_div_iff (raw_succ_ne x i) (raw_succ_ne x j)] at e
  exact sub_left_inj.mp (mul_left_cancel₀ (scale_ne x) e).symm

theorem normalized_zero {n : ℕ} (x : Ordered (n+3)) : normalized x 0 = 0 := by
  change poleOf x + poleOf x * (atInfinity x - atZero x) /
    (atZero x - atInfinity x) = 0
  field_simp [sub_ne_zero.mpr (Ne.symm (raw_distinct x).2.2)]
  ring

theorem normalized_one {n : ℕ} (x : Ordered (n+3)) : normalized x 1 = 1 := by
  change poleOf x + poleOf x * (atInfinity x - atZero x) /
    (atOne x - atInfinity x) = 1
  unfold poleOf
  field_simp [sub_ne_zero.mpr (raw_distinct x).1,sub_ne_zero.mpr (raw_distinct x).2.1]
  ; ring

def normFrame {n : ℕ} (x : Ordered (n+3)) : Fin (n+3) → Needle :=
  Fin.cases (⟨(x.2 0).val / scaleOf x,
    div_ne_zero (x.2 0).property (scale_ne x)⟩ : Needle)
    (fun i => ⟨(x.2 i.succ).val * (-(normalized x i - poleOf x)^2 / scaleOf x),
      mul_ne_zero (x.2 i.succ).property (div_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr (normalized_ne_pole x i).symm))) (scale_ne x))⟩)

def norm {n : ℕ} (x : Ordered (n+3)) : F n :=
  (⟨normalized x,normalized_inj x,normalized_zero x,normalized_one x⟩,normFrame x)

def normParams {n : ℕ} (x : Ordered (n+3)) : Params n :=
  (⟨(norm x,poleOf x),normalized_ne_pole x⟩, atInfinity x,⟨scaleOf x,scale_ne x⟩)

def den {n : ℕ} (w : Params n) (i : Fin (n+2)) : ℂ := w.1.val.1.1.val i - w.1.val.2

theorem den_ne {n : ℕ} (w : Params n) (i : Fin (n+2)) : den w i ≠ 0 :=
  sub_ne_zero.mpr (w.1.property i).symm

def raw {n : ℕ} (w : Params n) : Fin (n+3) → ℂ :=
  Fin.cases w.2.1 (fun i => w.2.1 + w.2.2.val / den w i)

theorem raw_inj {n : ℕ} (w : Params n) : Function.Injective (raw w) := by
  intro i j e
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      change w.2.1 = w.2.1 + w.2.2.val / den w j at e
      exact (div_ne_zero w.2.2.property (den_ne w j) (add_left_cancel (by simpa only [add_zero] using! e.symm))).elim
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      change w.2.1 + w.2.2.val / den w i = w.2.1 at e
      exact (div_ne_zero w.2.2.property (den_ne w i) (add_left_cancel (by simpa only [add_zero] using! e))).elim
    | succ j =>
      apply congrArg Fin.succ
      apply w.1.val.1.1.property.1
      have eq : w.2.2.val / den w i = w.2.2.val / den w j := add_left_cancel e
      rw [div_eq_div_iff (den_ne w i) (den_ne w j)] at eq
      exact sub_left_inj.mp (mul_left_cancel₀ w.2.2.property eq).symm

def rawFrame {n : ℕ} (w : Params n) : Frames (n+3) :=
  Fin.cases (⟨w.2.2.val * (w.1.val.1.2 0).val,
    mul_ne_zero w.2.2.property (w.1.val.1.2 0).property⟩ : Needle)
    (fun i => ⟨(w.1.val.1.2 i.succ).val * (-w.2.2.val / den w i ^ 2),
      mul_ne_zero (w.1.val.1.2 i.succ).property
        (div_ne_zero (neg_ne_zero.mpr w.2.2.property) (pow_ne_zero _ (den_ne w i)))⟩)

def affine {n : ℕ} (w : Params n) : Ordered (n+3) := (⟨raw w,raw_inj w⟩,rawFrame w)

section Inverse
variable {n : ℕ}

theorem atInfinity_affine (w : Params n) : atInfinity (affine w) = w.2.1 := rfl

theorem poleOf_affine (w : Params n) : poleOf (affine w) = w.1.val.2 := by
  let c := w.1.val.2
  let a := w.2.1
  let b := w.2.2.val
  have d0 : 0-c ≠ 0 := by
    simpa only [den,w.1.val.1.1.property.2.1] using! den_ne w 0
  have d1 : 1-c ≠ 0 := by
    simpa only [den,w.1.val.1.1.property.2.2] using! den_ne w 1
  apply (div_eq_iff (sub_ne_zero.mpr (raw_distinct (affine w)).2.1)).mpr
  change (a + b / (w.1.val.1.1.val 1 - c)) - a =
    c * ((a + b / (w.1.val.1.1.val 1 - c)) - (a + b / (w.1.val.1.1.val 0 - c)))
  rw [w.1.val.1.1.property.2.1,w.1.val.1.1.property.2.2]
  field_simp [d0,d1]
  ring

theorem scaleOf_affine (w : Params n) : scaleOf (affine w) = w.2.2.val := by
  have d0 : 0-w.1.val.2 ≠ 0 := by
    simpa only [den,w.1.val.1.1.property.2.1] using! den_ne w 0
  rw [scaleOf,poleOf_affine]
  change w.1.val.2 * (w.2.1 - (w.2.1 + w.2.2.val / (w.1.val.1.1.val 0 - w.1.val.2))) = _
  rw [w.1.val.1.1.property.2.1]
  field_simp [d0]
  ring

private theorem double_div (b d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) :
    b / (b/d) = d := by
  field_simp [hb,hd]

theorem normalized_affine (w : Params n) (i : Fin (n+2)) :
    normalized (affine w) i = w.1.val.1.1.val i := by
  rw [normalized,poleOf_affine,scaleOf_affine]
  change w.1.val.2 + w.2.2.val / (w.2.1 + w.2.2.val / den w i - w.2.1) = _
  rw [add_sub_cancel_left,double_div _ _ w.2.2.property (den_ne w i)]
  simp [den]

theorem raw_normParams (x : Ordered (n+3)) (i : Fin (n+3)) :
    raw (normParams x) i = x.1.val i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    change atInfinity x + scaleOf x / (normalized x j - poleOf x) = _
    rw [normalized,add_sub_cancel_left,double_div _ _ (scale_ne x) (raw_succ_ne x j)]
    abel

private theorem tangent_cancel (w b d : ℂ) (hb : b ≠ 0) (hd : d ≠ 0) :
    w * (-b / d^2) * (-d^2 / b) = w := by
  field_simp [hb,hd]

theorem normFrame_affine (w : Params n) :
    normFrame (affine w) = w.1.val.1.2 := by
  funext i
  apply Subtype.ext
  induction i using Fin.cases with
  | zero =>
    change (w.2.2.val * (w.1.val.1.2 0).val) / scaleOf (affine w) = _
    rw [scaleOf_affine,mul_comm, mul_div_cancel_right₀ _ w.2.2.property]
  | succ j =>
    change (w.1.val.1.2 j.succ).val * (-w.2.2.val / den w j ^ 2) *
      (-(normalized (affine w) j - poleOf (affine w))^2 / scaleOf (affine w)) = _
    rw [normalized_affine,poleOf_affine,scaleOf_affine]
    exact tangent_cancel _ _ _ w.2.2.property (den_ne w j)

theorem rawFrame_normParams (x : Ordered (n+3)) : rawFrame (normParams x) = x.2 := by
  funext i
  apply Subtype.ext
  induction i using Fin.cases with
  | zero =>
    change scaleOf x * ((x.2 0).val / scaleOf x) = _
    rw [mul_comm,div_mul_cancel₀ _ (scale_ne x)]
  | succ j =>
    change (x.2 j.succ).val * (-(normalized x j - poleOf x)^2 / scaleOf x) *
      (-scaleOf x / (normalized x j - poleOf x)^2) = _
    field_simp [scale_ne x,sub_ne_zero.mpr (normalized_ne_pole x j).symm]

theorem norm_affine (w : Params n) : norm (affine w) = w.1.val.1 :=
  Prod.ext (Subtype.ext (funext (normalized_affine w))) (normFrame_affine w)

theorem normParams_affine (w : Params n) : normParams (affine w) = w := by
  apply Prod.ext (Subtype.ext (Prod.ext (norm_affine w) (poleOf_affine w)))
  exact Prod.ext (atInfinity_affine w) (Subtype.ext (scaleOf_affine w))

theorem affine_normParams (x : Ordered (n+3)) : affine (normParams x) = x :=
  Prod.ext (Subtype.ext (funext (raw_normParams x))) (rawFrame_normParams x)

def affineEquiv (n : ℕ) : Params n ≃ Ordered (n+3) :=
  ⟨affine,normParams,normParams_affine,affine_normParams⟩
end Inverse

section Continuous
variable {n : ℕ}

theorem affCoord_cont (i : Fin (n+3)) :
    Continuous fun x : Ordered (n+3) => x.1.val i :=
  (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)

theorem affFrame_cont (i : Fin (n+3)) :
    Continuous fun x : Ordered (n+3) => (x.2 i).val :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

theorem poleOf_cont : Continuous (poleOf (n:=n)) :=
  ((affCoord_cont (1 : Fin (n+2)).succ).sub (affCoord_cont 0)).div₀
    ((affCoord_cont (1 : Fin (n+2)).succ).sub (affCoord_cont (0 : Fin (n+2)).succ))
    (fun x => sub_ne_zero.mpr (raw_distinct x).2.1)

theorem scaleOf_cont : Continuous (scaleOf (n:=n)) :=
  poleOf_cont.mul ((affCoord_cont 0).sub (affCoord_cont (0 : Fin (n+2)).succ))

theorem normalized_cont (i : Fin (n+2)) : Continuous fun x : Ordered (n+3) => normalized x i :=
  poleOf_cont.add (scaleOf_cont.div₀ ((affCoord_cont i.succ).sub (affCoord_cont 0))
    (fun x => raw_succ_ne x i))

theorem normFrame_cont : Continuous (normFrame (n:=n)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  induction i using Fin.cases with
  | zero =>
    exact (affFrame_cont 0).div₀ scaleOf_cont scale_ne
  | succ j =>
    exact (affFrame_cont j.succ).mul
      ((((normalized_cont j).sub poleOf_cont).pow 2).neg.div₀ scaleOf_cont scale_ne)

theorem norm_cont : Continuous (norm (n:=n)) :=
  ((continuous_pi normalized_cont).subtype_mk _).prodMk normFrame_cont

theorem normParams_cont : Continuous (normParams (n:=n)) :=
  ((norm_cont.prodMk poleOf_cont).subtype_mk _).prodMk
    ((affCoord_cont 0).prodMk (scaleOf_cont.subtype_mk _))

theorem normMarks_cont (i : Fin (n+2)) : Continuous fun f : F n => f.1.val i :=
  (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)

theorem normFrames_cont (i : Fin (n+3)) : Continuous fun f : F n => (f.2 i).val :=
  continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)

private theorem onPole_cont : Continuous fun w : Params n => w.1.val :=
  continuous_subtypeVal.comp continuous_fst

theorem den_cont (i : Fin (n+2)) : Continuous fun w : Params n => den w i :=
  ((normMarks_cont i).comp (continuous_fst.comp onPole_cont)).sub
    (continuous_snd.comp onPole_cont)

private theorem base_cont : Continuous fun w : Params n => w.2.1 :=
  continuous_fst.comp continuous_snd

private theorem coeff_cont : Continuous fun w : Params n => w.2.2.val :=
  continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)

theorem raw_cont : Continuous (raw (n:=n)) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => exact base_cont
  | succ j => exact base_cont.add (coeff_cont.div₀ (den_cont j) (fun w => den_ne w j))

theorem rawFrame_cont : Continuous (rawFrame (n:=n)) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  induction i using Fin.cases with
  | zero =>
    exact coeff_cont.mul ((normFrames_cont 0).comp (continuous_fst.comp onPole_cont))
  | succ j =>
    exact ((normFrames_cont j.succ).comp (continuous_fst.comp onPole_cont)).mul
      (coeff_cont.neg.div₀ ((den_cont j).pow 2) (fun w => pow_ne_zero _ (den_ne w j)))

theorem affine_cont : Continuous (affine (n:=n)) :=
  (raw_cont.subtype_mk _).prodMk rawFrame_cont

def affineHomeo (n : ℕ) : Params n ≃ₜ Ordered (n+3) where
  toEquiv := affineEquiv n
  continuous_toFun := affine_cont
  continuous_invFun := normParams_cont

end Continuous

section Fibres
variable {n : ℕ}

def normalize (n : ℕ) : C(Ordered (n+3), F n) := ⟨norm,norm_cont⟩

def finiteMark (n : ℕ) (i : Fin (n+2)) : C(F n,ℂ) := ⟨fun f => f.1.val i,normMarks_cont i⟩

def oneFrame : Needle := ⟨1,one_ne_zero⟩

def sectionAt (c : ℂ) : C({f : F n // ∀ i, c ≠ finiteMark n i f},Ordered (n+3)) where
  toFun f := affine (⟨(f.val,c),f.property⟩,0,oneFrame)
  continuous_toFun := affine_cont.comp (((continuous_subtypeVal.prodMk continuous_const).subtype_mk _).prodMk
    continuous_const)

theorem sectionAt_right (c : ℂ) (f : {f : F n // ∀ i, c ≠ finiteMark n i f}) :
    normalize n (sectionAt c f) = f.val :=
  norm_affine (⟨(f.val,c),f.property⟩,0,oneFrame)

theorem unbased : Special.UnbasedLifts (normalize n) :=
  Special.unbasedLifts_of_common_pole (normalize n) (finiteMark n) ∅
    (fun c _ => ⟨sectionAt c,sectionAt_right c⟩)

abbrev Punctures (f : F n) := (Set.range f.1.val)ᶜ
abbrev Fibre (f : F n) := ↥(Punctures f) × ℂ × Needle

theorem choose_pole {f : F n} (c : ↥(Punctures f)) (i : Fin (n+2)) :
    c.val ≠ f.1.val i := fun h => c.property ⟨i,h.symm⟩

def fibreCover (f : F n) (w : Fibre f) : Ordered (n+3) :=
  affine (⟨(f,w.1.val),choose_pole w.1⟩,w.2)

theorem fibreCover_cont (f : F n) : Continuous (fibreCover f) :=
  affine_cont.comp (((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).subtype_mk _).prodMk
    continuous_snd)

theorem fibreCover_image (f : F n) : fibreCover f '' Set.univ = normalize n ⁻¹' {f} := by
  ext x
  constructor
  · rintro ⟨w,-,rfl⟩
    exact norm_affine (⟨(f,w.1.val),choose_pole w.1⟩,w.2)
  · intro h
    have e : norm x = f := h
    let w : Fibre f := (⟨poleOf x,by
      rintro ⟨i,hi⟩
      have ex := congrArg (fun f : F n => f.1.val i) e
      exact normalized_ne_pole x i (hi.symm.trans ex.symm)⟩,
      atInfinity x, ⟨scaleOf x,scale_ne x⟩)
    refine ⟨w,Set.mem_univ _,?_⟩
    unfold fibreCover
    rw [show ((⟨(f,w.1.val),choose_pole w.1⟩,w.2) : Params n) = normParams x from
      Prod.ext (Subtype.ext (Prod.ext e.symm rfl)) rfl]
    exact affine_normParams x

theorem fibre_connected (f : F n) : IsPathConnected (normalize n ⁻¹' {f}) := by
  rw [←fibreCover_image f]
  haveI : PathConnectedSpace ↥(Punctures f) := isPathConnected_iff_pathConnectedSpace.mp
    (Special.complex_complement_pathConnected (Set.finite_range f.1.val).countable)
  haveI : PathConnectedSpace Needle := isPathConnected_iff_pathConnectedSpace.mp
    (Special.complex_complement_pathConnected (Set.countable_singleton (0 : ℂ)))
  letI : PathConnectedSpace (Fibre f) := {
    nonempty := ⟨(Classical.choice (inferInstance : Nonempty ↥(Punctures f)),0,oneFrame)⟩
    joined := fun a b => by
      obtain ⟨c⟩ := PathConnectedSpace.joined a.1 b.1
      obtain ⟨d⟩ := PathConnectedSpace.joined a.2.2 b.2.2
      exact ⟨c.prod ((Path.segment a.2.1 b.2.1).prod d)⟩ }
  exact isPathConnected_univ.image (fibreCover_cont f)

theorem fibres : Special.FibrePaths (normalize n) :=
  Special.fibrePaths_of_connected _ (fun x => fibre_connected (normalize n x))

theorem normalize_surj : Function.Surjective (normalize n) := by
  intro f
  haveI : PathConnectedSpace ↥(Punctures f) := isPathConnected_iff_pathConnectedSpace.mp
    (Special.complex_complement_pathConnected (Set.finite_range f.1.val).countable)
  let c : ↥(Punctures f) := Classical.choice inferInstance
  exact ⟨fibreCover f (c,0,oneFrame),norm_affine _⟩

theorem pole_open : IsOpen {q : F n × ℂ | ∀ i : Fin (n+2), q.2 ≠ q.1.1.val i} := by
  have eq : {q : F n × ℂ | ∀ i : Fin (n+2), q.2 ≠ q.1.1.val i} =
      ⋂ i : Fin (n+2), {q : F n × ℂ | q.2 ≠ q.1.1.val i} := by
    ext q
    simp
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun continuous_snd ((normMarks_cont i).comp continuous_fst)

theorem normalize_open : IsOpenMap (normalize n) :=
  isOpenMap_fst.comp ((pole_open (n:=n)).isOpenEmbedding_subtypeVal.isOpenMap.comp
    (isOpenMap_fst.comp (affineHomeo n).symm.isOpenMap))

theorem normalize_quotient : Topology.IsQuotientMap (normalize n) :=
  normalize_open.isQuotientMap (normalize n).continuous normalize_surj

end Fibres




end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
