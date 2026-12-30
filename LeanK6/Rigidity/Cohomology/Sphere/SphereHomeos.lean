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

public import LeanK6.Rigidity.Cohomology.Sphere.IsotopyCriterion
public import LeanK6.Rigidity.Cohomology.Sphere.FramedDiffeomorphism

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

variable {m : ℕ} {x y : Ordered m} {f g : Ambient}

theorem Relative.reindex (h : Relative x y f g) (π : Perm m) :
    Relative (relabel π x) (relabel π y) f g := by
  obtain ⟨F,rfl,rfl,k⟩ := h
  exact ⟨F,rfl,rfl,k.reindex π⟩

theorem relabel_inverse (x : Ordered m) (π : Perm m) :
    relabel π⁻¹ (relabel π x) = x :=
  (relabel π).symm_apply_apply x

theorem relabel_unique {π τ : Perm m} (hf : AffineAt x (relabel π x) f)
    (hg : AffineAt x (relabel τ x) f) : π = τ :=
  Equiv.Perm.ext fun i => x.1.property (OnePoint.coe_injective
    ((hf.mark i).symm.trans (hg.mark i)))

variable {α : Type*} (p : List α)

def productPath {π τ : young p.get} (a : DiskPath p π) (b : DiskPath p τ) : DiskPath p (π*τ) :=
  b.trans (a.map (relabel τ.val).continuous)

def framedHomeos : Subgroup Ambient where
  carrier := {f | Smooth.Diffeo f ∧ ∃ π : young p.get,
    AffineAt (Special.affineSource p) (relabel π.val (Special.affineSource p)) f}
  one_mem' := ⟨Smooth.Diffeo.refl,1,AffineAt.refl _⟩
  mul_mem' := by
    rintro f g ⟨hf,π,h⟩ ⟨hg,τ,k⟩
    exact ⟨hf.comp hg,π*τ,(h.reindex τ.val).product k⟩
  inv_mem' := by
    rintro f ⟨hf,π,h⟩
    refine ⟨hf.inv,π⁻¹,?_⟩
    have he := h.inverse.reindex π.val⁻¹
    rwa [relabel_inverse] at he

def fixedHomeos : Subgroup (framedHomeos p) where
  carrier := {f | Relative (Special.affineSource p) (Special.affineSource p) f.val 1}
  one_mem' := Relative.refl (AffineAt.refl _)
  mul_mem' := by
    intro f g hf hg
    have a : Relative _ _ f.val 1 := hf
    have b : Relative _ _ g.val 1 := hg
    exact (b.after a.first).trans ((show f.val * 1 = f.val by rw [mul_one]).symm ▸ a)
  inv_mem' := by
    intro f hf
    have a : Relative _ _ f.val 1 := hf
    have k := (a.after a.first.inverse).symm
    rw [inv_mul_cancel,mul_one] at k
    exact k

instance fixedHomeos_normal : (fixedHomeos p).Normal where
  conj_mem f hf g := by
    have k : Relative _ _ f.val 1 := hf
    obtain ⟨_,π,ha⟩ := g.property
    have e := ((k.before ha.inverse).after ha).reindex π.val⁻¹
    rw [relabel_inverse,one_mul,mul_inv_cancel,← mul_assoc] at e
    exact e

abbrev SphereClasses := framedHomeos p ⧸ fixedHomeos p

def classOf : framedHomeos p →* SphereClasses p := QuotientGroup.mk' _

theorem quotient_isotopy (f g : framedHomeos p) :
    classOf p f = classOf p g ↔
      ∃ π : young p.get,
        Relative (Special.affineSource p) (relabel π.val (Special.affineSource p)) f.val g.val := by
  rw [classOf,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · intro k
    obtain ⟨_,π,h⟩ := f.property
    have t : Relative _ _ (f.val⁻¹ * g.val) 1 := k
    exact ⟨π,((Relative.normalized h).mpr t).symm⟩
  rintro ⟨π,k⟩
  exact (Relative.normalized k.first).mp k.symm

def endpoint {π : young p.get} (A : Representative p π) : framedHomeos p :=
  ⟨A.sphere 1,A.diffeo 1,π,(Pushed.disk A).finish⟩

theorem endpoint_quotient {π : young p.get} (A B : Representative p π) :
    classOf p (endpoint p A) = classOf p (endpoint p B) ↔
      Relative (Special.affineSource p) (relabel π.val (Special.affineSource p))
        (A.sphere 1) (B.sphere 1) := by
  rw [quotient_isotopy]
  constructor
  · rintro ⟨τ,k⟩
    have e : τ = π := Subtype.ext (relabel_unique k.first (Pushed.disk A).finish)
    subst τ
    exact k
  exact fun h => ⟨π,h⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
