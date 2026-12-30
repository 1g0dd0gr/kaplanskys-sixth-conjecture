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

public import LeanK6.ColoredSpheres.RibbonOperators.Outer
public import LeanK6.Rigidity.FramedBraids.Units
public import LeanK6.Rigidity.Cohomology.Sphere.RightTurn
public import LeanK6.Rigidity.Cohomology.Geometry.MerSlide
public import LeanK6.Rigidity.Cohomology.Sphere.Mirror

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! §4.6. The marking scalars in both gauge relations, including their signs. -/

noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids
open LeanK6.PeriodMaps.Sphere Geo ColoredDisk.FramedLifts
set_option linter.unusedSectionVars false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5800
universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))

def charge (p : List (Fin n)) : kˣ := (p.map (curlUnit e T hs)).prod

theorem charge_prod (p : List (Fin n)) :
    charge e T hs p = ∏ i : Fin p.length, curlUnit e T hs (p.get i) := by
  change charge e T hs p = ∏ i, (curlUnit e T hs ∘ p.get) i
  rw [← Fin.prod_ofFn, ← List.map_ofFn, List.ofFn_get]
  rfl

theorem charge_cons (i : Fin n) (p : List (Fin n)) :
    charge e T hs (i::p) = curlUnit e T hs i * charge e T hs p := rfl

theorem whole_sign (p : List (Fin n)) (z : (word e p).X) :
    whole (letter e) T p z = (charge e T hs p).val • (word e p).act T.twist z := by
  induction p with
  | nil =>
    change k at z
    change z = (1:k) • trivial (k:=k) T.twist z
    rw [one_smul,trivial_apply,twist_counit T hs,one_mul]
  | cons i p ih =>
    change (letter e i).X ⊗[k] (word e p).X at z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]
    | tmul x y =>
      rw [charge_cons,Units.val_mul,whole_step (letter e) T hs,curlUnit_eq e T hs i,
        show whole (letter e) T p y = _ from ih y,map_smul,← Module.End.mul_apply,
        ← map_mul,T.curl_twist hs,map_one,Module.End.one_apply,LinearMap.smul_apply,
        Module.End.one_apply,TensorProduct.smul_tmul_smul,map_smul]

theorem full_sign (p : List (Fin n)) :
    artinAction e T p (DiskBraids.full p) = (charge e T hs p).val • 1 := by
  let t := (charge e T hs p).val
  have ht := whole_sign e T hs p
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (artinOf (letter e) T p (DiskBraids.full p) x).val = t • x.val
  rw [(tracks_whole (letter e) T p).artin (g:=DiskBraids.full p),ht,inv_apply,
    twist_counit T hs,one_smul]

variable [CharZero k]

theorem omitted_sign (i : Fin n) (p : List (Fin n)) :
    ∀ z : invSpace (word e (i::p)).act,
      inside (letter e) i (whole (letter e) T p) z.val =
        (charge e T hs p * (curlUnit e T hs i)⁻¹).val • z.val := by
  let a := (charge e T hs p).val
  have ha := whole_sign e T hs p
  have hb' : simple e i (antipode k T.twist) = (twistUnit e T hs i).val • 1 := by
    rw [Capsule.mirror e T hs]
    exact twistUnit_eq e T hs i
  let X := Fin (d i) → k
  let Y := (word e p).X
  have hf (z : X ⊗[k] Y) : inside (letter e) i (whole (letter e) T p) z =
      a • ((word e p).act T.twist).lTensor X z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,smul_add]
    | tmul x y =>
      change x ⊗ₜ[k] whole (letter e) T p y = _
      rw [ha,LinearMap.lTensor_tmul,TensorProduct.tmul_smul]
  intro z
  rw [Units.val_mul]
  change _ = (a * (twistUnit e T hs i).val) • z.val
  rw [hf,← slide (simple e i) (word e p).act T.twist z.val z.property,hb',mul_smul]
  congr 1


end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids
open LeanK6.PeriodMaps.Sphere Geo ColoredDisk.FramedLifts
set_option linter.unusedSectionVars false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5800
universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))

variable [CharZero k]

theorem first_shuffle (p : List (Fin n)) (g : Disk p.length)
    (hp : 0 < p.length) :
    ∃ q, shuffle p.length (g⁻¹) p = p.get (positions p.length g ⟨0,hp⟩) :: q := by
  have h : shuffle p.length (g⁻¹) p = List.ofFn (p.get ∘ strand g) := by
    simpa only [List.ofFn_get] using! strand_pull g p.get
  rw [h]
  suffices ∀ (m : ℕ) (f : Fin m → Fin n) (hm : 0<m), ∃q, List.ofFn f = f ⟨0,hm⟩ :: q by
    exact this p.length (p.get ∘ strand g) hp
  rintro (_|m) f hm
  · omega
  · rw [List.ofFn_succ]
    exact ⟨_,rfl⟩

theorem shifted_sign (p : List (Fin n)) (g : Disk p.length) (hp : 0 < p.length) :
    artinAction e T p (basedTwist p g⁻¹ 1 (p.length-1)) =
      (charge e T hs p * (curlUnit e T hs (p.get (positions p.length g ⟨0,hp⟩)))⁻¹ ^ 2).val • 1 := by
  let i := p.get (positions p.length g ⟨0,hp⟩)
  obtain ⟨q,hq⟩ := first_shuffle p g hp
  have he := shuffle_length g⁻¹ p
  rw [hq] at he
  have le : (i::q).length=p.length := he
  have per : (i::q).Perm p := hq ▸ shuffle_perm g⁻¹ p
  obtain ⟨f,hf,_,_⟩ := track_exists (letter e) T g⁻¹ rfl hq
  have hcharge : charge e T hs (i::q) = charge e T hs p :=
    (per.map (curlUnit e T hs)).prod_eq
  rw [charge_cons] at hcharge
  rw [← hcharge]
  have eq : (curlUnit e T hs i * charge e T hs q) * ((curlUnit e T hs i)⁻¹ ^ 2)
      = charge e T hs q * (curlUnit e T hs i)⁻¹ := by
    rw [mul_comm (curlUnit e T hs i),mul_assoc,sq,← mul_assoc (curlUnit e T hs i),
      mul_inv_cancel,one_mul]
  rw [eq]
  exact based_scalar (letter e) T hf (complement_tracks (letter e) T i q le)
    (omitted_sign e T hs i q)

theorem prefix_sign (p : List (Fin n)) (g : Disk p.length) (hp : 0 < p.length)
    (i : Fin p.length) (hi : positions p.length g ⟨p.length-1,by omega⟩ = i) :
    artinAction e T p (basedTwist p g⁻¹ 0 (p.length-1)) =
      (charge e T hs p * ((curlUnit e T hs (p.get i))⁻¹ ^ 2)).val • 1 := by
  let s := DiskBraids.over p.length 0 (p.length-1)
  have ht : s⁻¹ * DiskBraids.twist p.length 0 (p.length-1) * s =
      DiskBraids.twist p.length 1 (p.length-1) :=
    LocalSystems.Arithmetic.Ordered.Cluster.right_twist (by omega) le_rfl
  have pos : positions p.length s ⟨0,hp⟩ = ⟨p.length-1,by omega⟩ := by
    apply Fin.ext
    exact (Geo.PointCollisions.over_num (l:=0) (t:=p.length-1) (by omega) ⟨0,hp⟩).trans
      (by simp)
  have e' : basedTwist p (g*s)⁻¹ 1 (p.length-1) =
      basedTwist p g⁻¹ 0 (p.length-1) := by
    apply Subtype.ext
    simp only [basedTwist,inv_inv,← ht,mul_inv_rev,mul_assoc,mul_inv_cancel_left,
      inv_mul_cancel_left]
  have he := shifted_sign e T hs p (g*s) hp
  rw [e',map_mul,Equiv.Perm.mul_apply,pos,hi] at he
  exact he


end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
noncomputable section
open Module Coalgebra HopfAlgebra TensorProduct
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.GroundField LeanK6.PeriodMaps.InvariantIntegral DiskBraids
open LeanK6.PeriodMaps.Sphere Geo ColoredDisk.FramedLifts
set_option linter.unusedSectionVars false
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 6400
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5800
universe u v
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (antipode k (A:=J)))

open LeanK6.PeriodMaps.Atlas LeanK6.PeriodMaps.Atlas.Punctures
open Geo.Latitude Geo.Latitude.Ramification
open scoped Classical

theorem gauge_rigid (p : List (Fin n)) (b : DiskBraids.colored p)
    (z : Torus.Wind (Fin p.length))
    (hb : b.val = (twist p.length 0 p.length)⁻¹)
    (hz : ∀ j, (z j).toAdd = 1) :
    CurlFramed e T hs p (ColoredDisk.FramedLifts.braid p b * wind p z) = 1 := by
  have w : windingScalar p (curlUnit e T hs) z = charge e T hs p := by
    rw [charge_prod]
    change (∏ i, (curlUnit e T hs (p.get i)) ^ (z i).toAdd) = _
    simp only [hz,zpow_one]
  have h : DiskBraids.full p * b = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,hb]
    exact mul_inv_cancel _
  have a := congrArg (artinAction e T p) h
  rw [map_mul,full_sign e T hs p,smul_mul_assoc,one_mul,map_one] at a
  unfold CurlFramed
  rw [framedAction_pair,w]
  exact a

variable [CharZero k]

theorem gauge_pole (p : List (Fin n)) (b : DiskBraids.colored p)
    (z : Torus.Wind (Fin p.length)) (g : Disk p.length) (i : Fin p.length)
    (hi : positions p.length g ⟨p.length-1,by have := i.isLt; omega⟩ = i)
    (hb : b.val = g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length)
    (hz : ∀ j, (z j).toAdd = if j=i then -2 else 0) :
    CurlFramed e T hs p (ColoredDisk.FramedLifts.braid p b * wind p z) = 1 := by
  have w : windingScalar p (curlUnit e T hs) z = (curlUnit e T hs (p.get i))⁻¹ ^ 2 := by
    change (∏ j, (curlUnit e T hs (p.get j)) ^ (z j).toAdd) = _
    rw [Finset.prod_eq_single i]
    · rw [hz,ite_eq_left rfl,inv_pow,zpow_neg]
      rfl
    · intro j _ hj
      rw [hz,ite_eq_right hj,zpow_zero]
    · exact fun hh => (hh (Finset.mem_univ i)).elim
  have h : basedTwist p g⁻¹ 0 (p.length-1) * b = DiskBraids.full p := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,hb]
    simp only [basedTwist,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    rfl
  have a := congrArg (artinAction e T p) h
  rw [map_mul,prefix_sign e T hs p g (by have := i.isLt; omega) i hi,full_sign e T hs p,
    smul_mul_assoc,one_mul,Units.val_mul,← smul_smul] at a
  unfold CurlFramed
  rw [framedAction_pair,w]
  exact (smul_right_injective _ (charge e T hs p).ne_zero) a


end LeanK6.ColoredSpheres.Braid.RibbonOperators
end
