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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoLift
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import LeanK6.Rigidity.Cohomology.Geometry.SNCCover
public import LeanK6.Rigidity.Cohomology.Geometry.Torus
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Based functoriality with explicit endpoint identifications, and the
power map on a topological group's fundamental group. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LeanK6.PeriodMaps.Atlas PathClasses
open scoped unitInterval
set_option maxHeartbeats 850000

section Based
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

def pushAt (f : C(X,Y)) (b : f x = y) : FundamentalGroup X x →* FundamentalGroup Y y :=
  b ▸ push f.continuous x

theorem pushAt_loop (f : C(X,Y)) (b : f x = y) (p : Path x x) :
    pushAt f b (loop p) = loop ((p.map f.continuous).cast b.symm b.symm) := by
  subst y
  rfl

theorem pushAt_congr (f g : C(X,Y)) (b : f x = y) (c : g x = y)
    (h : ∀ t, f t = g t) : pushAt f b = pushAt g c := by
  cases ContinuousMap.ext h
  rfl

theorem pushAt_comp (f : C(X,Y)) (g : C(Y,Z)) (b : f x = y) (c : g y = z) :
    (pushAt g c).comp (pushAt f b) = pushAt (g.comp f) ((congrArg g b).trans c) := by
  subst y
  subst z
  apply MonoidHom.ext
  intro k
  obtain ⟨p,rfl⟩ := PathClasses.onto k
  simp only [MonoidHom.comp_apply,pushAt_loop]
  apply congrArg loop
  apply Path.ext
  funext t
  rfl

theorem pushAt_id : pushAt (ContinuousMap.id X) (rfl : (ContinuousMap.id X) x = x) = MonoidHom.id _ := by
  ext k
  obtain ⟨p,rfl⟩ := PathClasses.onto k
  rw [pushAt_loop]
  rfl

def pushHomeo (e : X ≃ₜ Y) (h : e x = y) : FundamentalGroup X x ≃* FundamentalGroup Y y where
  toFun := pushAt ⟨e,e.continuous⟩ h
  invFun := pushAt ⟨e.symm,e.symm.continuous⟩ ((congrArg e.symm h).symm.trans (e.symm_apply_apply x))
  map_mul' := map_mul _
  left_inv a := by
    let f : C(X,Y) := ⟨e,e.continuous⟩
    let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
    let b : g y = x := (congrArg e.symm h).symm.trans (e.symm_apply_apply x)
    change ((pushAt g b).comp (pushAt f h)) a = a
    rw [pushAt_comp,pushAt_congr (g.comp f) (ContinuousMap.id X) _ rfl (fun t => e.symm_apply_apply t),
      pushAt_id]
    rfl
  right_inv a := by
    let f : C(X,Y) := ⟨e,e.continuous⟩
    let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
    let b : g y = x := (congrArg e.symm h).symm.trans (e.symm_apply_apply x)
    change ((pushAt f h).comp (pushAt g b)) a = a
    rw [pushAt_comp,pushAt_congr (f.comp g) (ContinuousMap.id Y) _ rfl (fun t => e.apply_symm_apply t),
      pushAt_id]
    rfl

end Based

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def pointMul (p q : Path (1:G) 1) : Path (1:G) 1 where
  toFun t := p t * q t
  continuous_toFun := p.continuous.mul q.continuous
  source' := by rw [p.source,q.source,one_mul]
  target' := by rw [p.target,q.target,one_mul]

theorem loop_pointMul (p q : Path (1:G) 1) :
    PathClasses.loop (pointMul p q) = PathClasses.loop p * PathClasses.loop q := by
  let product : C(G × G,G) := ⟨fun a => a.1 * a.2,continuous_mul⟩
  let e := (pushAt product (show product (1,1) = (1:G) from one_mul _)).comp
    (PathClasses.prod (1:G) (1:G)).toMonoidHom
  have run (a b : Path (1:G) 1) : e (loop a,loop b) = loop (pointMul a b) := by
    change pushAt product _ (PathClasses.prod (1:G) (1:G) (loop a,loop b)) = _
    rw [PathClasses.prod_loop,pushAt_loop]
    rfl
  have r (a : Path (1:G) 1) : pointMul a (Path.refl _) = a :=
    Path.ext (funext fun t => mul_one _)
  have l (a : Path (1:G) 1) : pointMul (Path.refl _) a = a :=
    Path.ext (funext fun t => one_mul _)
  calc
    _ = e (loop p,loop q) := (run p q).symm
    _ = e ((loop p,1) * (1,loop q)) := by simp
    _ = _ := by
      rw [map_mul,←PathClasses.refl,run,run,r,l]

def pointPower (p : Path (1:G) 1) (r : ℕ) : Path (1:G) 1 where
  toFun t := p t ^ r
  continuous_toFun := p.continuous.pow r
  source' := by rw [p.source,one_pow]
  target' := by rw [p.target,one_pow]

theorem loop_pointPower (p : Path (1:G) 1) (r : ℕ) :
    PathClasses.loop (pointPower p r) = PathClasses.loop p ^ r := by
  induction r with
  | zero => rw [show pointPower p 0 = Path.refl 1 from Path.ext (funext fun _ => pow_zero _),PathClasses.refl,pow_zero]
  | succ r ih =>
    have e : pointPower p (r+1) = pointMul (pointPower p r) p :=
      Path.ext (funext fun _ => pow_succ _ _)
    rw [e,loop_pointMul,ih,pow_succ]

theorem pushAt_power (r : ℕ) (g : FundamentalGroup G (1:G)) :
    pushAt (⟨fun u:G => u ^ r,continuous_id.pow r⟩ : C(G,G)) (one_pow r) g = g ^ r := by
  obtain ⟨p,rfl⟩ := PathClasses.onto g
  rw [pushAt_loop]
  exact loop_pointPower p r

end Group

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-!
On a radial set with convex positive radii the unit-phase map induces an isomorphism
on based fundamental groups with the circle.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval
set_option maxHeartbeats 1000000
set_option maxRecDepth 4300
set_option linter.unusedSectionVars false

def direction (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨(‖z‖ : ℂ)⁻¹ * z,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem direction_continuous {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (c : Continuous f) (n : ∀x, f x ≠ 0) : Continuous (fun x => direction (f x) (n x)) :=
  (((Complex.continuous_ofReal.comp c.norm).inv₀
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (n x)))).mul c).subtype_mk _

theorem direction_pow {z : ℂ} (n : z ≠ 0) (k : ℕ) :
    direction (z^k) (pow_ne_zero k n) = direction z n ^ k := by
  apply Circle.coe_injective
  change (‖z^k‖ : ℂ)⁻¹ * z^k = ((direction z n : ℂ))^k
  change (‖z^k‖ : ℂ)⁻¹ * z^k = (((‖z‖:ℂ)⁻¹ * z)^k)
  rw [norm_pow,Complex.ofReal_pow,mul_pow,inv_pow]

theorem direction_ray (r : ℝ) (p : 0 < r) (u : Circle) :
    direction ((r:ℂ) * u) (mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') u.coe_ne_zero) = u := by
  apply Circle.coe_injective
  change (‖(r:ℂ) * u‖:ℂ)⁻¹ * ((r:ℂ) * u) = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,Circle.norm_coe,mul_one,
    ←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne'),one_mul]

theorem direction_reconstruct (z : ℂ) (n : z ≠ 0) :
    (‖z‖:ℂ) * (direction z n : ℂ) = z := by
  change (‖z‖:ℂ) * ((‖z‖:ℂ)⁻¹ * z) = z
  rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n)),one_mul]

section Radial
variable {S : Set ℂ} {D : Set ℝ} (hs : ∀z, z ∈ S ↔ ‖z‖ ∈ D)
  (dp : ∀d∈D,0<d) (a : S)

def rad (z : S) : D := ⟨‖z.val‖,(hs z.val).mp z.property⟩

include hs dp in
theorem radial_nonzero (z : S) : z.val ≠ 0 :=
  norm_pos_iff.mp (dp _ (rad hs z).property)

def angleOf : C(S,Circle) :=
  ⟨fun z => direction z.val (radial_nonzero hs dp z) /
    direction a.val (radial_nonzero hs dp a),
    (direction_continuous Subtype.val continuous_subtype_val (radial_nonzero hs dp)).div' continuous_const⟩

@[simp] theorem angleOf_base : angleOf hs dp a a = 1 := by simp [angleOf]

def radialHomeo : S ≃ₜ D × Circle where
  toFun z := (rad hs z,angleOf hs dp a z)
  invFun d := ⟨(d.1.val:ℂ) * (((d.2 * direction a.val (radial_nonzero hs dp a)) : Circle):ℂ),
    (hs _).mpr (by
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (dp _ d.1.property)]
      exact d.1.property)⟩
  left_inv z := Subtype.ext (by
    change (‖z.val‖:ℂ) * (((direction z.val (radial_nonzero hs dp z) /
      direction a.val (radial_nonzero hs dp a)) * direction a.val (radial_nonzero hs dp a) : Circle) : ℂ) = _
    rw [div_mul_cancel]
    exact direction_reconstruct _ _)
  right_inv := by
    rintro ⟨d,u⟩
    let v := u * direction a.val (radial_nonzero hs dp a)
    refine Prod.ext (Subtype.ext ?_) ?_
    · change ‖(d.val:ℂ) * (v:ℂ)‖ = d.val
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (dp _ d.property)]
    · change direction ((d.val:ℂ) * (v:ℂ)) _ / direction a.val (radial_nonzero hs dp a) = u
      rw [direction_ray _ (dp _ d.property)]
      simp [v]
  continuous_toFun :=
    continuous_subtype_val.norm.subtype_mk _ |>.prodMk (angleOf hs dp a).continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.mul continuous_const))

theorem radialHomeo_base : radialHomeo hs dp a a = (rad hs a,1) :=
  Prod.ext rfl (angleOf_base hs dp a)

def dropLeft {G H : Type*} [Group G] [Group H] [Subsingleton G] : (G × H) ≃* H where
  toFun := Prod.snd
  invFun h := (1,h)
  left_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem prod_right_push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (g : FundamentalGroup (X × Y) (x,y)) :
    ((LeanK6.PeriodMaps.Atlas.PathClasses.prod x y).symm g).2 =
      pushAt (⟨Prod.snd,continuous_snd⟩ : C(X × Y,Y)) rfl g := by
  obtain ⟨p,rfl⟩ := LeanK6.PeriodMaps.Atlas.PathClasses.onto g
  rw [pushAt_loop]
  rfl

def angleIso (conv : Convex ℝ D) : FundamentalGroup S a ≃* FundamentalGroup Circle 1 := by
  let d := rad hs a
  letI : ContractibleSpace D := conv.contractibleSpace ⟨d.val,d.property⟩
  letI : Subsingleton (Path.Homotopic.Quotient d d) := inferInstance
  letI : Subsingleton (FundamentalGroup D d) := ⟨fun g h => CategoryTheory.End.ext
    (show unpack g = unpack h from Subsingleton.elim _ _)⟩
  exact (pushHomeo (radialHomeo hs dp a) (radialHomeo_base hs dp a)).trans
    ((LeanK6.PeriodMaps.Atlas.PathClasses.prod d (1:Circle)).symm.trans dropLeft)

theorem angleIso_apply (conv : Convex ℝ D) (g : FundamentalGroup S a) :
    angleIso hs dp a conv g = pushAt (angleOf hs dp a) (angleOf_base hs dp a) g := by
  change ((LeanK6.PeriodMaps.Atlas.PathClasses.prod (rad hs a) (1:Circle)).symm
    (pushAt ⟨radialHomeo hs dp a,(radialHomeo hs dp a).continuous⟩ (radialHomeo_base hs dp a) g)).2 = _
  rw [prod_right_push,←MonoidHom.comp_apply,pushAt_comp]
  rfl

end Radial

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-!
The positive angular generator and the action of the Kummer power map on the punctured
disk.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

theorem needleRadius (z : ℂ) : z ∈ Punctures.punctured ↔ ‖z‖ ∈ Ioi (0:ℝ) :=
  norm_pos_iff.symm

theorem holeRadius (z : ℂ) : z ∈ window true ↔ ‖z‖ ∈ Ioo (0:ℝ) 1 := by
  simp [window,norm_pos_iff,and_comm]

theorem needlePositive : ∀ x ∈ Ioi (0:ℝ), 0 < x := fun _ h => h

theorem holePositive : ∀ x ∈ Ioo (0:ℝ) 1, 0 < x := fun _ h => h.1

abbrev needleAngle :=
  angleOf needleRadius needlePositive Punctures.one.upper

abbrev holeAngle (a : Hole) := angleOf holeRadius holePositive a

abbrev holeIso (a : Hole) := angleIso holeRadius holePositive a (convex_Ioo 0 1)

def angular : Path (1:Circle) 1 :=
  (Latitude.Block.ringPath.map needleAngle.continuous).cast
    (angleOf_base needleRadius needlePositive Punctures.one.upper).symm
    (angleOf_base needleRadius needlePositive Punctures.one.upper).symm

def circleWind : Multiplicative ℤ ≃* FundamentalGroup Circle 1 :=
  Punctures.degree.symm.trans
    (angleIso needleRadius needlePositive Punctures.one.upper (convex_Ioi 0))

theorem circleWind_step : circleWind (Multiplicative.ofAdd 1) = loop angular := by
  change angleIso needleRadius needlePositive Punctures.one.upper (convex_Ioi 0)
    (Punctures.degree.symm (Multiplicative.ofAdd 1)) = _
  rw [←Punctures.degree_rotation,MulEquiv.symm_apply_apply,Latitude.rotation_door]
  change angleIso needleRadius needlePositive Punctures.one.upper (convex_Ioi 0)
    (loop Latitude.Block.ringPath) = _
  rw [angleIso_apply,pushAt_loop]
  rfl

def circularEmbed (a : Hole) : C(Circle,Hole) :=
  ⟨fun u => (radialHomeo holeRadius holePositive a).symm (rad holeRadius a,u),
    (radialHomeo holeRadius holePositive a).symm.continuous.comp
      (continuous_const.prodMk continuous_id)⟩

@[simp] theorem circularEmbed_one (a : Hole) : circularEmbed a 1 = a := by
  change (radialHomeo holeRadius holePositive a).symm (rad holeRadius a,1) = _
  rw [←radialHomeo_base holeRadius holePositive a,(radialHomeo holeRadius holePositive a).symm_apply_apply]

theorem circularEmbed_val (a : Hole) (u : Circle) :
    (circularEmbed a u).val = a.val * (u:ℂ) := by
  change (‖a.val‖:ℂ) * ((u : ℂ) * (direction a.val (radial_nonzero holeRadius holePositive a) : ℂ)) = _
  rw [mul_comm (u : ℂ),←mul_assoc,direction_reconstruct]

def circle (a : Hole) : Path a a :=
  (angular.map (circularEmbed a).continuous).cast (circularEmbed_one a).symm (circularEmbed_one a).symm

theorem hole_angle_circle (a : Hole) : holeIso a (loop (circle a)) = loop angular := by
  rw [angleIso_apply,pushAt_loop]
  apply congrArg loop
  apply Path.ext
  funext t
  change (radialHomeo holeRadius holePositive a
    ((radialHomeo holeRadius holePositive a).symm (rad holeRadius a,angular t))).2 = angular t
  rw [(radialHomeo holeRadius holePositive a).apply_symm_apply]

def diskWind (a : Hole) : Multiplicative ℤ ≃* FundamentalGroup Hole a :=
  circleWind.trans (holeIso a).symm

theorem diskWind_step (a : Hole) :
    diskWind a (Multiplicative.ofAdd 1) = loop (circle a) := by
  apply (holeIso a).injective
  change (holeIso a) ((holeIso a).symm (circleWind (Multiplicative.ofAdd 1))) = _
  rw [MulEquiv.apply_symm_apply,circleWind_step,hole_angle_circle]

section Power
variable (r : ℕ) [NeZero r]

def holePower : C(Hole,Hole) := ⟨power r true,power_continuous r true⟩

def circlePower : C(Circle,Circle) := ⟨fun z => z^r,continuous_id.pow r⟩

theorem power_angle (a z : Hole) :
    holeAngle (power r true a) (power r true z) = (holeAngle a z)^r := by
  change direction (z.val^r) _ / direction (a.val^r) _ =
    (direction z.val _ / direction a.val _) ^ r
  rw [direction_pow,direction_pow,div_pow]

theorem push_angle_power (a : Hole) (g : FundamentalGroup Hole a) :
    holeIso (power r true a) (push (power_continuous r true) a g) =
      (holeIso a g) ^ r := by
  let b := power r true a
  let f := holePower r
  let pa := holeAngle a
  let pb := holeAngle b
  have ea : pa a = 1 := angleOf_base _ _ _
  have eb : pb b = 1 := angleOf_base _ _ _
  have ep : circlePower r (1:Circle) = 1 := one_pow r
  rw [angleIso_apply,angleIso_apply]
  change pushAt pb eb (pushAt f (rfl : f a = b) g) = (pushAt pa ea g)^r
  change ((pushAt pb eb).comp (pushAt f (rfl : f a = b))) g = _
  rw [pushAt_comp]
  have e : pushAt (pb.comp f) ((congrArg pb (rfl : f a = b)).trans eb) =
      pushAt ((circlePower r).comp pa) ((congrArg (circlePower r) ea).trans ep) :=
    pushAt_congr _ _ _ _ (power_angle r a)
  rw [e,←pushAt_comp,MonoidHom.comp_apply]
  exact pushAt_power r (pushAt pa ea g)

theorem diskWind_power (a : Hole) (n : Multiplicative ℤ) :
    push (power_continuous r true) a (diskWind a n) =
      diskWind (power r true a) (n^r) := by
  apply (holeIso (power r true a)).injective
  rw [push_angle_power]
  change ((holeIso a) ((holeIso a).symm (circleWind n))) ^ r =
    (holeIso _) ((holeIso _).symm (circleWind (n^r)))
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,map_pow]

end Power

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end


/-!
An r-fold Kummer cover multiplies each coordinate winding by r. For r divisible by the
monodromy exponent, the pulled-back local system is trivial.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Set LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.PathClasses
open scoped unitInterval
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {J : Type*}

abbrev Wind (J : Type*) := Latitude.Torus.Wind J

def polyWind (a : Poly J true) : Wind J ≃* FundamentalGroup (Poly J true) a :=
  (MulEquiv.piCongrRight (fun i => diskWind (a i))).trans (PathClasses.pi a)

section Axis
variable [DecidableEq J]

def sideLoop (a : Poly J true) (i j : J) : Path (a j) (a j) :=
  if j=i then circle (a j) else Path.refl (a j)

def meridian (a : Poly J true) (i : J) : Path a a :=
  Path.pi (as:=a) (bs:=a) (sideLoop a i)

theorem polyWind_axis (a : Poly J true) (i : J) :
    polyWind a (Latitude.Torus.axis i) = loop (meridian a i) := by
  have e : (fun j => diskWind (a j) ((Latitude.Torus.axis i) j)) =
      fun j => loop (sideLoop a i j) := by
    funext j
    by_cases h : j=i
    · subst j
      rw [Latitude.Torus.axis,Pi.mulSingle_eq_same,diskWind_step,sideLoop,ite_eq_left rfl]
    · rw [Latitude.Torus.axis,Pi.mulSingle_eq_of_ne h,map_one,sideLoop,ite_eq_right h,PathClasses.refl]
  change PathClasses.pi (Y:=fun _ : J => Hole) a
    (fun j => diskWind (a j) ((Latitude.Torus.axis i) j)) = _
  rw [e,PathClasses.pi_loop]
  rfl

end Axis

section MultiPower
variable (r : ℕ) [NeZero r]

theorem push_pi_power (a : Poly J true) (g : ∀i, FundamentalGroup Hole (a i)) :
    push (polyMap_continuous r J true) a (PathClasses.pi a g) =
      PathClasses.pi (coveringMap r J true a) (fun i => push (power_continuous r true) (a i) (g i)) := by
  classical
  choose p hp using fun i => PathClasses.onto (g i)
  have eq : g = fun i => loop (p i) := funext fun i => (hp i).symm
  subst g
  rw [PathClasses.pi_loop,push_loop]
  simp only [push_loop,PathClasses.pi_loop]
  rfl

theorem polyWind_power (a : Poly J true) (g : Wind J) :
    push (polyMap_continuous r J true) a (polyWind a g) =
      polyWind (coveringMap r J true a) (g^r) := by
  change push (polyMap_continuous r J true) a (PathClasses.pi a (fun i => diskWind (a i) (g i))) =
    PathClasses.pi (coveringMap r J true a) (fun i => diskWind ((coveringMap r J true a) i) ((g^r) i))
  rw [push_pi_power]
  apply congrArg (PathClasses.pi (coveringMap r J true a))
  funext i
  exact diskWind_power r (a i) (g i)

theorem push_meridian_power [DecidableEq J] (a : Poly J true) (i : J) :
    push (polyMap_continuous r J true) a (loop (meridian a i)) =
      loop (meridian (coveringMap r J true a) i) ^ r := by
  rw [←polyWind_axis,polyWind_power,map_pow,polyWind_axis]

theorem kill_monodromy_of_powers [Fintype J] [DecidableEq J] {G : Type*} [Group G]
    (a : Poly J true) (ρ : FundamentalGroup (Poly J true) (coveringMap r J true a) →* G)
    (h : ∀i, (ρ (loop (meridian (coveringMap r J true a) i))) ^ r = 1) :
    ρ.comp (push (polyMap_continuous r J true) a) = 1 := by
  let F := (ρ.comp (push (polyMap_continuous r J true) a)).comp (polyWind a).toMonoidHom
  have e : F = 1 := by
    apply MonoidHom.eq_of_eqOn_dense (Latitude.Torus.generated (J:=J))
    rintro _ ⟨i,rfl⟩
    change ρ (push (polyMap_continuous r J true) a (polyWind a (Latitude.Torus.axis i))) = 1
    rw [polyWind_axis,push_meridian_power,map_pow,h]
  ext z
  obtain ⟨g,rfl⟩ := (polyWind a).surjective z
  exact DFunLike.congr_fun e g

end MultiPower

abbrev half : Hole := ⟨(1/2:ℂ),by
  refine ⟨?_,fun _ => by norm_num⟩
  norm_num [norm_div]⟩

abbrev middle (J : Type*) : Poly J true := fun _ => half

theorem finite_exponent {A G : Type*} [Group A] [Group G] (ρ : A →* G)
    (fin : (Set.range ρ).Finite) :
    ∃ r : ℕ, 0 < r ∧ ∀a, ρ a ^ r = 1 := by
  letI : Finite ρ.range := fin.to_subtype
  refine ⟨Nat.card ρ.range,Nat.card_pos,fun a => ?_⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x:=(⟨ρ a,a,rfl⟩ : ρ.range)))

theorem kill_finite_monodromy [Fintype J] [DecidableEq J] {G : Type*} [Group G]
    (ρ : FundamentalGroup (Poly J true) (middle J) →* G) (fin : (Set.range ρ).Finite) :
    ∃ (r : ℕ) (hr : 0 < r), letI : NeZero r := ⟨hr.ne'⟩
      ∃ (a : Poly J true) (b : coveringMap r J true a = middle J),
        ρ.comp (pushAt (⟨coveringMap r J true,polyMap_continuous r J true⟩ : C(_, _)) b) = 1 := by
  obtain ⟨r,hr,hit⟩ := finite_exponent ρ fin
  letI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨a,b⟩ := polyMap_onto r J true (middle J)
  let p : C(Poly J true,Poly J true) := ⟨coveringMap r J true,polyMap_continuous r J true⟩
  let c := pushAt (ContinuousMap.id (Poly J true)) (show _ = middle J from b)
  refine ⟨r,hr,a,b,?_⟩
  have e := kill_monodromy_of_powers r a (ρ.comp c) (fun i => hit _)
  change (ρ.comp c).comp (pushAt p (rfl : p a = coveringMap r J true a)) = 1 at e
  rw [MonoidHom.comp_assoc] at e
  change ρ.comp ((pushAt (ContinuousMap.id (Poly J true)) b).comp
    (pushAt p (rfl : p a = coveringMap r J true a))) = 1 at e
  rw [pushAt_comp] at e
  exact e

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
