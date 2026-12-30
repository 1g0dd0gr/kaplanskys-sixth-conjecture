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

public import LeanK6.ColoredSpheres.Cabling.Three

@[expose] public section

/-! §4.2. The group of the four-pointed sphere in terms of twists. The
explicit triangle presentation with its four marking rotations is the
group of three ordered marks in a disk modulo r-th powers of twists.
The rotation of the outer boundary is the fourth marking rotation. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Four
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

variable (r : ℕ)

/-- Commuting elements of order dividing r define a homomorphism on the
group of frame rotations. -/
theorem exists_frames {M : Type*} [Group M] {n : ℕ} (c : Fin n → M) (hc : ∀ i, c i ^ r = 1)
    (comm : ∀ i j, Commute (c i) (c j)) :
    ∃ u : Frames r n →* M, ∀ i, u (turn r i) = c i := by
  let φ (i : Fin n) : Root r →* M :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift r
      ⟨zmultiplesHom (Additive M) (Additive.ofMul (c i)), by
        change ((r : ℤ) • Additive.ofMul (c i)) = 0
        rw [natCast_zsmul,← ofMul_pow,hc,ofMul_one]⟩)
  have hφ (i : Fin n) (a : ℤ) : φ i (Multiplicative.ofAdd (a : ZMod r)) = c i ^ a := by
    change Additive.toMul (ZMod.lift r _ (a : ZMod r)) = c i ^ a
    rw [ZMod.lift_coe]
    rfl
  have all : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y) := by
    intro i j _ x y
    obtain ⟨a,ha⟩ := ZMod.intCast_surjective x.toAdd
    obtain ⟨b,hb⟩ := ZMod.intCast_surjective y.toAdd
    rw [show x = Multiplicative.ofAdd (a : ZMod r) from ha.symm ▸ rfl,
      show y = Multiplicative.ofAdd (b : ZMod r) from hb.symm ▸ rfl,hφ,hφ]
    exact ((comm i j).zpow_left a).zpow_right b
  refine ⟨MonoidHom.noncommPiCoprod φ all,fun i => ?_⟩
  rw [turn,MonoidHom.noncommPiCoprod_mulSingle]
  have h := hφ i 1
  rwa [Int.cast_one,zpow_one] at h

variable {r}

theorem frames_power {m : ℕ} (a b : ℕ) (h : a ≤ b) (hb : b ≤ m) :
    ((geo r m a b)⁻¹) ^ r = 1 := by rw [inv_pow,geo_power h hb,inv_one]

/-- The twists about two disks, freed of the turns of the frames in them. -/
theorem zero_form : geo r 3 1 3 * (geo r 3 1 2)⁻¹ * (geo r 3 2 3)⁻¹ =
    QuotientGroup.mk' _ ((⟨gen 3 1 ^ 2,gen_sq 1⟩,1) : Motion 3) := by
  simp only [geo,← map_inv,← map_mul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change twist 3 1 2 * (twist 3 1 1)⁻¹ * (twist 3 2 1)⁻¹ = gen 3 1 ^ 2
    simp only [twist,under,over,mul_one,one_mul,inv_one,pow_two]
  · funext k
    fin_cases k <;> rfl

theorem one_form : geo r 3 0 2 * (geo r 3 0 1)⁻¹ * (geo r 3 1 2)⁻¹ =
    QuotientGroup.mk' _ ((⟨gen 3 0 ^ 2,gen_sq 0⟩,1) : Motion 3) := by
  simp only [geo,← map_inv,← map_mul]
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change twist 3 0 2 * (twist 3 0 1)⁻¹ * (twist 3 1 1)⁻¹ = gen 3 0 ^ 2
    simp only [twist,under,over,mul_one,one_mul,inv_one,pow_two]
  · funext k
    fin_cases k <;> rfl

theorem three_twists :
    gen 3 1 ^ 2 * gen 3 0 ^ 2 = twist 3 0 3 * (gen 3 1 * gen 3 0 ^ 2 * (gen 3 1)⁻¹)⁻¹ := by
  have b := (relations 3).three 0 (by omega)
  change gen 3 0 * gen 3 1 * gen 3 0 = gen 3 1 * gen 3 0 * gen 3 1 at b
  rw [full_word,eq_mul_inv_iff_mul_eq]
  generalize gen 3 0 = x at b ⊢
  generalize gen 3 1 = y at b ⊢
  have b' (t) : x*(y*(x*t)) = y*(x*(y*t)) := by
    rw [← mul_assoc,← mul_assoc,b,mul_assoc,mul_assoc]
  have c (t) : y*(x*(y*(y*(x*t)))) = x*(y*(y*(x*(y*t)))) := by
    rw [← b' (y*(x*t)),b' t]
  have e : y*(y*(x*(y*(y*(x*1))))) = x*(y*(y*(x*(y*(y*1))))) := by rw [c,c]
  simp only [pow_two,mul_assoc]
  rw [b' (x*y⁻¹),b' y⁻¹,mul_inv_cancel]
  simpa only [mul_one] using e

theorem full_commute (g : Disk 3) : Commute (twist 3 0 3) g := by
  induction g using disk_induction with
  | one => exact Commute.one_right _
  | atom i =>
    by_cases h : i+1 < 3
    · exact commute_twist_gen (by omega) (by omega) (by omega)
    · rw [(relations 3).small i (by omega)]
      exact Commute.one_right _
  | inv g h => exact h.inv_right
  | mul g h a b => exact a.mul_right b

/-- The product of the two peripheral loops is the inverse of the third
one, up to the rotation of the outer boundary. -/
theorem lantern_power :
    ((QuotientGroup.mk' _ ((⟨gen 3 1 ^ 2,gen_sq 1⟩,1) : Motion 3) : Twisted 3 r) *
      QuotientGroup.mk' _ ((⟨gen 3 0 ^ 2,gen_sq 0⟩,1) : Motion 3)) ^ r = 1 := by
  let full : ordered 3 := ⟨twist 3 0 3,twist_pure _ _ _⟩
  let third : ordered 3 := ⟨gen 3 1 * gen 3 0 ^ 2 * (gen 3 1)⁻¹,
    orderedNormal.conj_mem _ (gen_sq 0) _⟩
  have ht : third ∈ round 3 := ⟨gen 3 1,0,2,by omega,by rw [twist_two]⟩
  have hf : full ∈ round 3 := twist_round (by omega)
  have e : ((⟨gen 3 1 ^ 2,gen_sq 1⟩,1) : Motion 3) * (⟨gen 3 0 ^ 2,gen_sq 0⟩,1) =
      (full,1) * (third,1)⁻¹ := by
    apply Prod.ext
    · exact Subtype.ext three_twists
    · rfl
  have c : Commute ((full,1) : Motion 3) (third,1)⁻¹ :=
    (Prod.commute_iff.mpr ⟨Subtype.ext (full_commute _),Commute.one_left _⟩ :
      Commute ((full,1) : Motion 3) (third,1)).inv_right
  rw [← map_mul,e,map_mul,(c.map _).mul_pow,round_power hf,map_inv,inv_pow,round_power ht,
    inv_one,one_mul]

variable (r)

/-- The three inner frames among the four markings. -/
def innerFrames : Torus.Wind (Fin 3) →* Frames r 4 where
  toFun w i := if h : i.val < 3 then
    Multiplicative.ofAdd (((w ⟨i.val,h⟩).toAdd : ℤ) : ZMod r) else 1
  map_one' := by
    funext i
    split_ifs with h
    · change Multiplicative.ofAdd (((0 : ℤ)) : ZMod r) = 1
      rw [Int.cast_zero]; rfl
    · rfl
  map_mul' u v := by
    funext i
    by_cases h : i.val < 3
    · simp only [dite_eq_left h,Pi.mul_apply]
      change Multiplicative.ofAdd ((((u ⟨i.val,h⟩).toAdd + (v ⟨i.val,h⟩).toAdd : ℤ)) : ZMod r) = _
      rw [Int.cast_add]; rfl
    · simp only [dite_eq_right h,Pi.mul_apply,mul_one]

theorem inner_axis (i : Fin 3) : innerFrames r (Torus.axis i) = turn r i.castSucc := by
  funext j
  change (if h : j.val < 3 then
    Multiplicative.ofAdd (((Torus.axis i ⟨j.val,h⟩).toAdd : ℤ) : ZMod r) else 1) = _
  by_cases e : j = i.castSucc
  · subst j
    rw [dite_eq_left (show i.castSucc.val < 3 from i.isLt),turn,Pi.mulSingle_eq_same]
    change Multiplicative.ofAdd (((Torus.axis i i).toAdd : ℤ) : ZMod r) = _
    rw [Torus.axis,Pi.mulSingle_eq_same]
    change Multiplicative.ofAdd (((1 : ℤ)) : ZMod r) = _
    rw [Int.cast_one]
  · rw [turn,Pi.mulSingle_eq_of_ne e]
    split_ifs with h
    · have ne : (⟨j.val,h⟩ : Fin 3) ≠ i := fun q => e (Fin.ext (show j.val = i.val from congrArg Fin.val q))
      rw [Torus.axis,Pi.mulSingle_eq_of_ne ne]
      change Multiplicative.ofAdd (((0 : ℤ)) : ZMod r) = 1
      rw [Int.cast_zero]; rfl
    · rfl

/-- The value of the full braid twist: it differs from the inverse
rotation of the outer boundary by the turns of the three inner frames. -/
def boundaryTurn : Framed r :=
  rotation r 0 * rotation r 1 * rotation r 2 * (rotation r 3)⁻¹

theorem boundary_central (x : Framed r) : Commute x (boundaryTurn r) := by
  have c (i : Fin 4) : Commute x (rotation r i) := Subgroup.mem_center_iff.mp (central r i) x
  exact (((c 0).mul_right (c 1)).mul_right (c 2)).mul_right (c 3).inv_right

theorem frame_central (t : Frames r 4) (x : Framed r) : Commute x ((1,t) : Framed r) :=
  Prod.commute_iff.mpr ⟨Commute.one_right _,Commute.all _ _⟩

def motionToFramed : Motion 3 →* Framed r :=
  (ofThree (one r) (zero r) (boundaryTurn r) (boundary_central r _) (boundary_central r _)).noncommCoprod
    ((MonoidHom.inr (Triangle r) (Frames r 4)).comp (innerFrames r))
    (fun _ w => frame_central r (innerFrames r w) _)

theorem motion_framed_apply (b : ordered 3) (w : Torus.Wind (Fin 3)) :
    motionToFramed r (b,w) =
      ofThree (one r) (zero r) (boundaryTurn r) (boundary_central r _) (boundary_central r _) b *
        (1,innerFrames r w) := rfl

theorem framed_power (t : Frames r 4) : ((1,t) : Framed r) ^ r = 1 :=
  Prod.ext (one_pow r) (frame_power r t)

theorem framed_turning (x : Motion 3) (h : x ∈ turning 3) : motionToFramed r x ^ r = 1 := by
  rcases h with ⟨b,hb,rfl⟩|⟨i,rfl⟩
  · rw [motion_framed_apply,map_one]
    change (_ * (1 : Framed r)) ^ r = 1
    rw [mul_one]
    refine ofThree_round _ _ _ _ _ ?_ ?_ ?_ ?_ hb
    · exact Prod.ext (b_power r) (one_pow r)
    · exact Prod.ext (a_power r) (one_pow r)
    · refine Prod.ext ?_ (by
        rw [Prod.pow_snd]
        change ((1 : Frames r 4)*1) ^ r = 1
        rw [mul_one,one_pow])
      rw [Prod.pow_fst]
      change (Four.b r * Four.a r) ^ r = 1
      have e : Four.b r * Four.a r = (Four.a r)⁻¹*(Four.a r*Four.b r)*(Four.a r)⁻¹⁻¹ := by
        rw [inv_mul_cancel_left,inv_inv]
      rw [e,conj_pow,ab_power,mul_one,mul_inv_cancel]
    · have e : boundaryTurn r = (1,turn r 0 * turn r 1 * turn r 2 * (turn r 3)⁻¹) := by
        refine Prod.ext ?_ rfl
        change (1 : Triangle r)*1*1*1⁻¹ = 1
        simp only [mul_one,inv_one]
      rw [e]
      exact framed_power r _
  · rw [motion_framed_apply,map_one,one_mul]
    exact framed_power r _

def toFramed : Twisted 3 r →* Framed r := Twisted.lift (motionToFramed r) (framed_turning r)

theorem to_word (b : ordered 3) (w : Torus.Wind (Fin 3)) :
    toFramed r (QuotientGroup.mk' _ (b,w)) =
      ofThree (one r) (zero r) (boundaryTurn r) (boundary_central r _) (boundary_central r _) b *
        (1,innerFrames r w) := rfl

theorem to_zero : toFramed r (QuotientGroup.mk' _ ((⟨gen 3 1 ^ 2,gen_sq 1⟩,1) : Motion 3)) = zero r := by
  rw [to_word,ofThree_second,map_one]
  exact mul_one _

theorem to_one : toFramed r (QuotientGroup.mk' _ ((⟨gen 3 0 ^ 2,gen_sq 0⟩,1) : Motion 3)) = one r := by
  rw [to_word,ofThree_first,map_one]
  exact mul_one _

theorem to_frame (j : Fin 3) : toFramed r (geo r 3 j.val (j.val+1))⁻¹ = rotation r j.castSucc := by
  have e : (geo r 3 j.val (j.val+1))⁻¹ = QuotientGroup.mk' _ ((1,Torus.axis j) : Motion 3) := by
    rw [geo,← map_inv]
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      change (twist 3 j.val (j.val+1-j.val))⁻¹ = 1
      rw [show j.val+1-j.val = 1 by omega]
      simp only [twist,under,over,mul_one,inv_one]
    · funext k
      change (span 3 j.val (j.val+1) k)⁻¹ = Torus.axis j k
      by_cases h : k = j
      · subst k
        rw [span,ite_eq_left ⟨le_rfl,by omega⟩,Torus.axis,Pi.mulSingle_eq_same]
        rfl
      · have : k.val ≠ j.val := fun e => h (Fin.ext e)
        rw [span,ite_eq_right (by omega),Torus.axis,Pi.mulSingle_eq_of_ne h,inv_one]
  rw [e,to_word,map_one,one_mul,inner_axis]
  rfl

theorem to_boundary : toFramed r (geo r 3 0 3)⁻¹ = rotation r 3 := by
  have e : innerFrames r (span 3 0 3) = (turn r 0 * turn r 1 * turn r 2)⁻¹ := by
    have h : span 3 0 3 = (Torus.axis 0 * Torus.axis 1 * Torus.axis 2)⁻¹ := by
      funext k
      fin_cases k <;> rfl
    rw [h,map_inv,map_mul,map_mul,inner_axis,inner_axis,inner_axis]
    rfl
  have h : toFramed r (geo r 3 0 3) = boundaryTurn r * (1,(turn r 0 * turn r 1 * turn r 2)⁻¹) := by
    rw [← e]
    change toFramed r (QuotientGroup.mk' _
      ((⟨twist 3 0 3,twist_pure _ _ _⟩,span 3 0 3) : Motion 3)) = _
    rw [to_word,ofThree_full]
  rw [map_inv,h]
  apply Prod.ext
  · change ((1 : Triangle r)*1*1*1⁻¹*1)⁻¹ = 1
    simp only [mul_one,inv_one]
  · change ((turn r 0 * turn r 1 * turn r 2 * (turn r 3)⁻¹) * (turn r 0 * turn r 1 * turn r 2)⁻¹)⁻¹ =
      turn r 3
    rw [mul_right_comm,mul_inv_cancel,one_mul,inv_inv]

/-- The four marking rotations: the three inner frames and the outer
boundary. The orientation of a rotation is opposite to that of a twist. -/
def fourTurn (r : ℕ) (j : Fin 4) : Twisted 3 r :=
  if j.val = 3 then (geo r 3 0 3)⁻¹ else (geo r 3 j.val (j.val+1))⁻¹

theorem fourTurn_commute (j : Fin 4) (x : Twisted 3 r) : Commute (fourTurn r j) x := by
  have full : Commute (geo r 3 0 3) x := by
    obtain ⟨⟨b,w⟩,rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact Commute.map (Prod.commute_iff.mpr
      ⟨Subtype.ext (full_commute b.val).eq,Commute.all _ _⟩) _
  rw [fourTurn]
  split_ifs with h
  · exact full.inv_left
  · have e : geoMotion 3 j.val (j.val+1) = (1,span 3 j.val (j.val+1)) := by
      apply Prod.ext
      · apply Subtype.ext
        change twist 3 j.val (j.val+1-j.val) = 1
        rw [show j.val+1-j.val = 1 by omega]
        simp only [twist,under,over,mul_one]
      · rfl
    rw [geo,e]
    exact (wind_commute _ x).inv_left

theorem fourTurn_power (j : Fin 4) : fourTurn r j ^ r = 1 := by
  rw [fourTurn]
  split_ifs with h
  · exact frames_power 0 3 (by omega) le_rfl
  · exact frames_power _ _ (by omega) (by omega)

/-- §4.2. The explicit group of the four-pointed sphere is the group of
ordered motions of three marks in a disk, modulo the powers of twists. -/
theorem exists_four [NeZero r] : ∃ e : Framed r ≃* Twisted 3 r,
    e (zero r) = geo r 3 1 3 * (geo r 3 1 2)⁻¹ * (geo r 3 2 3)⁻¹ ∧
    e (one r) = geo r 3 0 2 * (geo r 3 0 1)⁻¹ * (geo r 3 1 2)⁻¹ ∧
    ∀ j, e (rotation r j) = fourTurn r j := by
  let x : Twisted 3 r := QuotientGroup.mk' _ ((⟨gen 3 1 ^ 2,gen_sq 1⟩,1) : Motion 3)
  let y : Twisted 3 r := QuotientGroup.mk' _ ((⟨gen 3 0 ^ 2,gen_sq 0⟩,1) : Motion 3)
  obtain ⟨u,hu⟩ := exists_frames r (fourTurn r) (fourTurn_power r)
    (fun i j => fourTurn_commute r i _)
  have center (t : Frames r 4) : u t ∈ Subgroup.center (Twisted 3 r) := by
    have h : t ∈ (Subgroup.center (Twisted 3 r)).comap u := by
      have le : ⊤ ≤ (Subgroup.center (Twisted 3 r)).comap u := by
        rw [← Four.turns_generate r 4,Subgroup.closure_le]
        rintro _ ⟨i,rfl⟩
        change u (turn r i) ∈ Subgroup.center _
        rw [hu,Subgroup.mem_center_iff]
        exact fun g => (fourTurn_commute r i g).symm
      exact le (Subgroup.mem_top t)
    exact h
  have hx : x ^ r = 1 := by
    have h := round_power (r := r) (twist_round (m := 3) (l := 1) (t := 2) (by omega))
    simp only [twist_two] at h
    exact h
  have hy : y ^ r = 1 := by
    have h := round_power (r := r) (twist_round (m := 3) (l := 0) (t := 2) (by omega))
    simp only [twist_two] at h
    exact h
  obtain ⟨f,fx,fy,-,fu⟩ := lift_lantern r x y (x*y)⁻¹ u center 1
    (by rw [mul_inv_cancel,map_one]) hx hy
    (by rw [inv_pow,lantern_power,inv_one])
  have back : (toFramed r).comp f = MonoidHom.id _ := by
    apply MonoidHom.eq_of_eqOn_dense (Four.generate r)
    rintro _ (rfl|rfl|⟨i,rfl⟩)
    · change toFramed r (f (zero r)) = zero r
      rw [fx]; exact to_zero r
    · change toFramed r (f (one r)) = one r
      rw [fy]; exact to_one r
    · change toFramed r (f (rotation r i)) = rotation r i
      rw [rotation,fu,hu,fourTurn]
      split_ifs with h
      · have : i = 3 := Fin.ext h
        subst i
        exact to_boundary r
      · exact to_frame r ⟨i.val,by omega⟩
  have forth : f.comp (toFramed r) = MonoidHom.id _ := by
    have fr (j : Fin 4) : f (toFramed r (fourTurn r j)) = fourTurn r j := by
      have e : toFramed r (fourTurn r j) = rotation r j := by
        rw [fourTurn]
        split_ifs with h
        · have : j = 3 := Fin.ext h
          subst j
          exact to_boundary r
        · exact to_frame r ⟨j.val,by omega⟩
      rw [e,rotation,fu,hu]
    have inv {g : Twisted 3 r} (h : f (toFramed r g⁻¹) = g⁻¹) : f (toFramed r g) = g := by
      rw [map_inv,map_inv] at h
      exact inv_injective h
    have h₀ : f (toFramed r (geo r 3 0 1)) = geo r 3 0 1 := inv (fr 0)
    have h₁ : f (toFramed r (geo r 3 1 2)) = geo r 3 1 2 := inv (fr 1)
    have h₂ : f (toFramed r (geo r 3 2 3)) = geo r 3 2 3 := inv (fr 2)
    have h₃ : f (toFramed r (geo r 3 0 3)) = geo r 3 0 3 := inv (fr 3)
    have hx' : f (toFramed r x) = x := by rw [to_zero,fx]
    have hy' : f (toFramed r y) = y := by rw [to_one,fy]
    have ex : geo r 3 1 3 = x * geo r 3 2 3 * geo r 3 1 2 := by
      rw [show x = _ from (zero_form (r := r)).symm]; simp only [inv_mul_cancel_right]
    have ey : geo r 3 0 2 = y * geo r 3 1 2 * geo r 3 0 1 := by
      rw [show y = _ from (one_form (r := r)).symm]; simp only [inv_mul_cancel_right]
    apply hom_ext
    intro a b hab hb
    change f (toFramed r (geo r 3 a b)) = geo r 3 a b
    have cases : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 3) ∨ (a = 0 ∧ b = 2) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · rw [ex,map_mul,map_mul,map_mul,map_mul,hx',h₁,h₂]
    · rw [ey,map_mul,map_mul,map_mul,map_mul,hy',h₀,h₁]
  refine ⟨MonoidHom.toMulEquiv f (toFramed r) back forth,?_,?_,?_⟩
  · exact fx.trans zero_form.symm
  · exact fy.trans one_form.symm
  · intro j
    exact (fu (turn r j)).trans (hu j)

/-- The identification of the two descriptions of the four-point group. -/
def fourGroup [NeZero r] : Framed r ≃* Twisted 3 r := (exists_four r).choose

theorem four_zero [NeZero r] :
    fourGroup r (zero r) = geo r 3 1 3 * (geo r 3 1 2)⁻¹ * (geo r 3 2 3)⁻¹ :=
  (exists_four r).choose_spec.1

theorem four_one [NeZero r] :
    fourGroup r (one r) = geo r 3 0 2 * (geo r 3 0 1)⁻¹ * (geo r 3 1 2)⁻¹ :=
  (exists_four r).choose_spec.2.1

theorem four_rotation [NeZero r] (j : Fin 4) : fourGroup r (rotation r j) = fourTurn r j :=
  (exists_four r).choose_spec.2.2 j

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
