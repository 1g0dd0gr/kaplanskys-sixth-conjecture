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

public import LeanK6.ColoredSpheres.RibbonOperators.Loops
public import LeanK6.Rigidity.Cohomology.Sphere.RightTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.ColoredSpheres.Braid.RibbonOperators
open DiskBraids
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

universe u v w
variable {k : Type u} {J : Type v} [Field k] [Ring J] [HopfAlgebra k J]
variable {I : Type w} (C : I → Label k J) (T : Crossing k J)

local notation "A" => fun p => Label.act (wordOf C p)

theorem twist_conjugate_leading {m l t : ℕ} (ht : l+t ≤ m) :
    ∃ a : DiskBraids.Disk m, twist m l t = a⁻¹ * twist m 0 t * a := by
  induction l with
  | zero => exact ⟨1,by rw [inv_one,one_mul,mul_one]⟩
  | succ l ih =>
    obtain ⟨a,ha⟩ := ih (by omega)
    have e : MulAut.conj (over m l t) (twist m (l+1) t) = twist m l t := by
      apply LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Ordered.Cluster.move_twist
      intro j hj h
      rw [MulAut.conj_apply,over_shift (by omega) hj h,mul_inv_cancel_right]
    refine ⟨a * over m l t,?_⟩
    rw [MulAut.conj_apply] at e
    calc
      _ = (over m l t)⁻¹ * twist m l t * over m l t := by rw [← e]; group
      _ = _ := by rw [ha,mul_inv_rev]; simp only [mul_assoc]

theorem artinOf_conjugate_leading (p : List I) (g : colored p) (hg : g ∈ turns p) :
    ∃ q s : List I, ∃ F : invSpace (A p) ≃ₗ[k] invSpace (A (q++s)),
      (artinOf C T (q++s) (cut (q++s) 0 q.length)).comp F.toLinearMap =
        F.toLinearMap.comp (artinOf C T p g) := by
  obtain ⟨c,l,t,ht,hg⟩ := hg
  obtain ⟨b,hb⟩ := twist_conjugate_leading ht
  let a := b * c
  have eg : g.val = a⁻¹ * twist p.length 0 t * a := by
    simp only [a,hg,hb,mul_inv_rev,mul_assoc]
  let q := (shuffle p.length a p).take t
  let s := (shuffle p.length a p).drop t
  have eq : shuffle p.length a p = q ++ s := (List.take_append_drop t _).symm
  have len : (q++s).length = p.length := by rw [← eq,shuffle_length]
  have et : q.length = t := by
    simp only [q,List.length_take,shuffle_length,Nat.min_eq_left (show t ≤ p.length by omega)]
  obtain ⟨f,hf,hw,_⟩ := track_exists C T a rfl eq
  let F := onInvEquiv _ _ f hw.equiv
  let u := cut (q++s) 0 q.length
  have hu : Tracks C T (twist p.length 0 t) (liftLoop C T u).val := by
    rw [← len,← et]
    exact liftLoop_track C T u
  have hh := hf.cat (hu.cat hf.inv)
  rw [← eg] at hh
  refine ⟨q,s,F,LinearMap.ext fun x => Subtype.ext ?_⟩
  change (artinOf C T (q++s) u (F x)).val = (F (artinOf C T p g x)).val
  rw [artin_val,show (F (artinOf C T p g x)).val = f (artinOf C T p g x).val from rfl,
    hh.artin (g:=g),LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem artinOf_pow_of_leading {r : ℕ}
    (h : ∀ p q : List I, (artinOf C T (p++q) (cut (p++q) 0 p.length))^r = 1)
    (p : List I) (g : colored p) (hg : g ∈ turns p) : (artinOf C T p g)^r = 1 := by
  obtain ⟨q,s,F,e⟩ := artinOf_conjugate_leading C T p g hg
  have eq := Module.End.commute_pow_left_of_commute e r
  rw [h] at eq
  exact LinearMap.ext fun x => F.injective (LinearMap.congr_fun eq.symm x)

end LeanK6.ColoredSpheres.Braid.RibbonOperators
