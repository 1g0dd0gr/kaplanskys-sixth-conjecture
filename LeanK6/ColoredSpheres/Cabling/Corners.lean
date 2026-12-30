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

public import LeanK6.ColoredSpheres.Cabling.Moduli

@[expose] public section

set_option autoImplicit false

/-! §4.3. The pentagon of the five-pointed sphere. Its five sides are the
clutchings of the interval of the four-pointed sphere at ea, ab, bc, cd
and de, and its corners are the points with two nodes. On the chosen
lifts the two sides through a corner give the same point: by the
refinement of the tree for nested disks at four corners, and for
disjoint disks at the corner of ea and bc. The pentagon is the lift that
takes these values on the sides of the parameter pentagon. -/
noncomputable section
namespace LeanK6.PeriodMaps.Harmonic.RealChambers
open Pentagon

variable {h : Theory} {r : ℕ} [NeZero r] {M : TwistedSpheres h r} (K : RealChambers M)

/-- The clutching of the interval along a side of the pentagon. -/
def sideValue : Fin 5 → unitInterval → M.X 4
  | 0 => fun x => M.glue (t := 3) (s := 2) (a := 0) (by omega) (by omega) (K.chamber x) M.point
  | 1 => fun x => M.glue (t := 3) (s := 2) (a := 1) (by omega) (by omega) (K.chamber x) M.point
  | 2 => fun x => M.glue (t := 3) (s := 2) (a := 2) (by omega) (by omega) (K.chamber x) M.point
  | 3 => fun x => M.glue (t := 2) (s := 3) (a := 0) (by omega) (by omega) M.point (K.chamber x)
  | 4 => fun x => M.glue (t := 2) (s := 3) (a := 1) (by omega) (by omega) M.point
      (K.rot (K.chamber x))

/-- The coordinate of the interval along a side, as in `parameter`. -/
def chart : Fin 5 → Point → unitInterval
  | 0 => fun z => ⟨1 - Pentagon.b z, by
      obtain ⟨i,j⟩ := (box z).2.2.2.2
      exact ⟨by linarith,by linarith⟩⟩
  | 1 => fun z => ⟨Pentagon.v z, v_mem z⟩
  | 2 => fun z => ⟨Pentagon.u z, u_mem z⟩
  | 3 => fun z => ⟨Pentagon.u z, u_mem z⟩
  | 4 => fun z => ⟨Pentagon.a z, (box z).2.2.2.1⟩

theorem X_edge (z w : Point) (x : unitInterval) :
    Pentagon.X (edge z w x) = (1 - (x:ℝ)) * Pentagon.X z + (x:ℝ) * Pentagon.X w := rfl

theorem Y_edge (z w : Point) (x : unitInterval) :
    Pentagon.Y (edge z w x) = (1 - (x:ℝ)) * Pentagon.Y z + (x:ℝ) * Pentagon.Y w := rfl

theorem ea_X (x : unitInterval) : Pentagon.X (ea x) = 2 := by
  rw [ea,X_edge]; norm_num [Pentagon.X,x₂,x₃] <;> ring

theorem ea_Y (x : unitInterval) : Pentagon.Y (ea x) = 1 - x := by
  rw [ea,Y_edge]; norm_num [Pentagon.Y,x₂,x₃] <;> ring

theorem ab_X (x : unitInterval) : Pentagon.X (ab x) = 0 := by
  rw [ab,X_edge]; norm_num [Pentagon.X,x₀,x₄]

theorem bc_X (x : unitInterval) : Pentagon.X (bc x) = 1 + x := by
  rw [bc,X_edge]; norm_num [Pentagon.X,x₁,x₂] <;> ring

theorem bc_Y (x : unitInterval) : Pentagon.Y (bc x) = 2 - x := by
  rw [bc,Y_edge]; norm_num [Pentagon.Y,x₁,x₂] <;> ring

theorem cd_X (x : unitInterval) : Pentagon.X (cd x) = 2 * x := by
  rw [cd,X_edge]; norm_num [Pentagon.X,x₄,x₃] <;> ring

theorem cd_Y (x : unitInterval) : Pentagon.Y (cd x) = 0 := by
  rw [cd,Y_edge]; norm_num [Pentagon.Y,x₄,x₃]

theorem de_X (x : unitInterval) : Pentagon.X (de x) = x := by
  rw [de,X_edge]; norm_num [Pentagon.X,x₀,x₁] <;> ring

theorem de_Y (x : unitInterval) : Pentagon.Y (de x) = 2 := by
  rw [de,Y_edge]; norm_num [Pentagon.Y,x₀,x₁]; ring

theorem rot_zero : K.rot (K.chamber 0) = K.chamber 1 := by
  simpa only [unitInterval.symm_one] using K.chamber_rot 1

theorem rot_one : K.rot (K.chamber 1) = K.chamber 0 := by
  simpa only [unitInterval.symm_zero] using K.chamber_rot 0

/-- The corner of ea and bc: two disjoint disks. -/
theorem corner_ea_bc : K.sideValue 0 0 = K.sideValue 2 1 := by
  change M.glue (t := 3) (s := 2) (n := 4) (a := 0) (by omega) (by omega) (K.chamber 0) M.point =
    M.glue (t := 3) (s := 2) (n := 4) (a := 2) (by omega) (by omega) (K.chamber 1) M.point
  rw [K.chamber_zero,K.chamber_one]
  exact M.disjoint (t := 2) (s := 2) (u := 2) (m := 3) (l := 3) (n := 4) (a := 0) (b := 1) (c := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) M.point M.point M.point

/-- The corner of ea and cd: nested disks. -/
theorem corner_ea_cd : K.sideValue 0 1 = K.sideValue 3 1 := by
  change M.glue (t := 3) (s := 2) (n := 4) (a := 0) (by omega) (by omega) (K.chamber 1) M.point =
    M.glue (t := 2) (s := 3) (n := 4) (a := 0) (by omega) (by omega) M.point (K.chamber 1)
  rw [K.chamber_one]
  exact (M.nested (t := 2) (s := 2) (u := 2) (m := 3) (l := 3) (n := 4) (a := 0) (b := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    M.point M.point M.point).symm

/-- The corner of ab and cd: nested disks. -/
theorem corner_ab_cd : K.sideValue 1 1 = K.sideValue 3 0 := by
  change M.glue (t := 3) (s := 2) (n := 4) (a := 1) (by omega) (by omega) (K.chamber 1) M.point =
    M.glue (t := 2) (s := 3) (n := 4) (a := 0) (by omega) (by omega) M.point (K.chamber 0)
  rw [K.chamber_zero,K.chamber_one]
  exact (M.nested (t := 2) (s := 2) (u := 2) (m := 3) (l := 3) (n := 4) (a := 0) (b := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    M.point M.point M.point).symm

/-- The corner of ab and de: nested disks, after the rotation. -/
theorem corner_ab_de : K.sideValue 1 0 = K.sideValue 4 0 := by
  change M.glue (t := 3) (s := 2) (n := 4) (a := 1) (by omega) (by omega) (K.chamber 0) M.point =
    M.glue (t := 2) (s := 3) (n := 4) (a := 1) (by omega) (by omega) M.point (K.rot (K.chamber 0))
  rw [K.rot_zero,K.chamber_zero,K.chamber_one]
  exact (M.nested (t := 2) (s := 2) (u := 2) (m := 3) (l := 3) (n := 4) (a := 1) (b := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    M.point M.point M.point).symm

/-- The corner of bc and de: nested disks, after the rotation. -/
theorem corner_bc_de : K.sideValue 2 0 = K.sideValue 4 1 := by
  change M.glue (t := 3) (s := 2) (n := 4) (a := 2) (by omega) (by omega) (K.chamber 0) M.point =
    M.glue (t := 2) (s := 3) (n := 4) (a := 1) (by omega) (by omega) M.point (K.rot (K.chamber 1))
  rw [K.rot_one,K.chamber_zero]
  exact (M.nested (t := 2) (s := 2) (u := 2) (m := 3) (l := 3) (n := 4) (a := 1) (b := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    M.point M.point M.point).symm

open Classical in
/-- §4.3. The lift of the closed real chamber of five marks. -/
def pentagon (z : Point) : M.X 4 :=
  if Pentagon.X z = 2 ∧ Pentagon.Y z ≤ 1 then K.sideValue 0 (chart 0 z)
  else if Pentagon.X z = 0 then K.sideValue 1 (chart 1 z)
  else if Pentagon.X z + Pentagon.Y z = 3 then K.sideValue 2 (chart 2 z)
  else if Pentagon.Y z = 0 then K.sideValue 3 (chart 3 z)
  else K.sideValue 4 (chart 4 z)

theorem side_ea (x : unitInterval) : K.pentagon (ea x) =
    M.glue (t := 3) (s := 2) (a := 0) (by omega) (by omega) (K.chamber (parameter 0 x)) M.point := by
  have h1 : Pentagon.X (ea x) = 2 ∧ Pentagon.Y (ea x) ≤ 1 :=
    ⟨ea_X x,by rw [ea_Y]; linarith [x.2.1]⟩
  unfold pentagon
  rw [ite_eq_left h1]
  rfl

theorem side_ab (x : unitInterval) : K.pentagon (ab x) =
    M.glue (t := 3) (s := 2) (a := 1) (by omega) (by omega) (K.chamber (parameter 1 x)) M.point := by
  have h1 : ¬(Pentagon.X (ab x) = 2 ∧ Pentagon.Y (ab x) ≤ 1) := by
    rw [ab_X]; norm_num
  unfold pentagon
  rw [ite_eq_right h1,ite_eq_left (ab_X x)]
  rfl

theorem side_bc (x : unitInterval) : K.pentagon (bc x) =
    M.glue (t := 3) (s := 2) (a := 2) (by omega) (by omega) (K.chamber (parameter 2 x)) M.point := by
  by_cases h1 : Pentagon.X (bc x) = 2 ∧ Pentagon.Y (bc x) ≤ 1
  · have e : x = 1 := Subtype.ext (by
      have q := h1.1
      rw [bc_X] at q
      show (x:ℝ) = 1
      linarith)
    subst e
    rw [show bc 1 = ea 0 from bc.target.trans ea.source.symm,K.side_ea 0,(parameter 0).source,
      (parameter 2).target]
    exact K.corner_ea_bc
  · have h2 : ¬Pentagon.X (bc x) = 0 := by
      rw [bc_X]; intro q; linarith [x.2.1]
    have h3 : Pentagon.X (bc x) + Pentagon.Y (bc x) = 3 := by
      rw [bc_X,bc_Y]; ring
    unfold pentagon
    rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3]
    rfl

theorem side_cd (x : unitInterval) : K.pentagon (cd x) =
    M.glue (t := 2) (s := 3) (a := 0) (by omega) (by omega) M.point (K.chamber (parameter 3 x)) := by
  by_cases h1 : Pentagon.X (cd x) = 2 ∧ Pentagon.Y (cd x) ≤ 1
  · have e : x = 1 := Subtype.ext (by
      have q := h1.1
      rw [cd_X] at q
      show (x:ℝ) = 1
      linarith)
    subst e
    rw [show cd 1 = ea 1 from cd.target.trans ea.target.symm,K.side_ea 1,(parameter 0).target,
      (parameter 3).target]
    exact K.corner_ea_cd
  · by_cases h2 : Pentagon.X (cd x) = 0
    · have e : x = 0 := Subtype.ext (by
        rw [cd_X] at h2
        show (x:ℝ) = 0
        linarith)
      subst e
      rw [show cd 0 = ab 1 from cd.source.trans ab.target.symm,K.side_ab 1,(parameter 1).target,
        (parameter 3).source]
      exact K.corner_ab_cd
    · have h3 : ¬Pentagon.X (cd x) + Pentagon.Y (cd x) = 3 := by
        rw [cd_X,cd_Y]; intro q; linarith [x.2.2]
      unfold pentagon
      rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left (cd_Y x)]
      rfl

theorem side_de (x : unitInterval) : K.pentagon (de x) =
    M.glue (t := 2) (s := 3) (a := 1) (by omega) (by omega) M.point
      (K.rot (K.chamber (parameter 4 x))) := by
  by_cases h2 : Pentagon.X (de x) = 0
  · have e : x = 0 := Subtype.ext (by
      rw [de_X] at h2
      exact h2)
    subst e
    rw [show de 0 = ab 0 from de.source.trans ab.source.symm,K.side_ab 0,(parameter 1).source,
      (parameter 4).source]
    exact K.corner_ab_de
  · by_cases h3 : Pentagon.X (de x) + Pentagon.Y (de x) = 3
    · have e : x = 1 := Subtype.ext (by
        rw [de_X,de_Y] at h3
        show (x:ℝ) = 1
        linarith)
      subst e
      rw [show de 1 = bc 0 from de.target.trans bc.source.symm,K.side_bc 0,(parameter 2).source,
        (parameter 4).target]
      exact K.corner_bc_de
    · have h1 : ¬(Pentagon.X (de x) = 2 ∧ Pentagon.Y (de x) ≤ 1) := by
        rw [de_X]; rintro ⟨q,-⟩; linarith [x.2.2]
      have h4 : ¬Pentagon.Y (de x) = 0 := by
        rw [de_Y]; norm_num
      unfold pentagon
      rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4]
      rfl

end LeanK6.PeriodMaps.Harmonic.RealChambers
end
