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

public import LeanK6.Rigidity.Cohomology.Sphere.SphereHomeos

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

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)

def pushedLabel (f : framedHomeos p) : young p.get :=
  (show ∃ π : young p.get,
    AffineAt (Special.affineSource p) (relabel π.val (Special.affineSource p)) f.val
    from f.property.2).choose

include h in
theorem chosenPath (f : framedHomeos p) :
    ∃ a : DiskPath p (pushedLabel p f), Pushed f.val a :=
  (show ∃ π : young p.get,
    AffineAt (Special.affineSource p) (relabel π.val (Special.affineSource p)) f.val
    from f.property.2).choose_spec.push_of_diffeo (by omega) f.property.1

include h in
theorem motion (f : framedHomeos p) :
    ∃ (π : young p.get) (a : DiskPath p π), Pushed f.val a :=
  ⟨pushedLabel p f,chosenPath p h f⟩

def readMap (f : framedHomeos p) : MappingClass p h :=
  ⟨pushedLabel p f,Quotient.mk _ (onSphere p h (chosenPath p h f).choose)⟩

theorem readMap_eq {f : framedHomeos p} {π : young p.get} {a : DiskPath p π}
    (ha : Pushed f.val a) :
    readMap p h f = ⟨π,Quotient.mk _ (onSphere p h a)⟩ := by
  have H := (chosenPath p h f).choose_spec
  have e : π = pushedLabel p f := Subtype.ext (relabel_unique ha.finish H.finish)
  subst π
  exact congrArg (fun u => (⟨_,u⟩ : MappingClass p h))
    (Quotient.sound ((onSphere_iff h H ha).mpr (Relative.refl ha.finish)))

theorem readMap_iff (f g : framedHomeos p) :
    readMap p h f = readMap p h g ↔ classOf p f = classOf p g := by
  obtain ⟨π,a,ha⟩ := motion p h f
  obtain ⟨τ,b,hb⟩ := motion p h g
  rw [readMap_eq p h ha,readMap_eq p h hb,quotient_isotopy]
  constructor
  · intro e
    have he : π = τ := congrArg Sigma.fst e
    subst τ
    exact ⟨π,(onSphere_iff h ha hb).mp (Quotient.exact (eq_of_heq (Sigma.mk.inj e).2))⟩
  rintro ⟨ν,k⟩
  have he : π = ν := Subtype.ext (relabel_unique ha.finish k.first)
  have he' : τ = ν := Subtype.ext (relabel_unique hb.finish k.last)
  subst π
  subst τ
  exact congrArg (fun u => (⟨ν,u⟩ : MappingClass p h))
    (Quotient.sound ((onSphere_iff h ha hb).mpr k))

theorem readMap_mul (f g : framedHomeos p) :
    readMap p h (f*g) = readMap p h f * readMap p h g := by
  obtain ⟨π,a,ha⟩ := motion p h f
  obtain ⟨τ,b,hb⟩ := motion p h g
  have ht : Pushed (f*g).val (productPath p a b) := hb.trans (ha.reindex τ.val)
  rw [readMap_eq p h ht,readMap_eq p h ha,readMap_eq p h hb]
  change _ = (action p).routeMul _ _ _
  rw [Action.routeMul_mk]
  apply congrArg (fun u => (⟨π*τ,Quotient.mk _ u⟩ : MappingClass p h))
  apply Path.ext
  funext t
  simp only [onSphere,productPath,Path.cast_coe,Path.map_coe,Function.comp_apply,Path.trans_apply]
  split <;> rfl

def readClass : SphereClasses p → MappingClass p h :=
  Quotient.lift (readMap p h) (fun f g e => (readMap_iff p h f g).mpr (Quotient.sound e))

theorem readClass_mk (f : framedHomeos p) : readClass p h (classOf p f) = readMap p h f := rfl

theorem readClass_endpoint {π : young p.get} (A : Representative p π) :
    readClass p h (classOf p (endpoint p A)) = mappingElement p h A :=
  readMap_eq p h (f := endpoint p A) (Pushed.disk A)

theorem readClass_bijective : Function.Bijective (readClass p h) := by
  constructor
  · intro u v
    induction u,v using Quotient.inductionOn₂ with
    | _ f g => exact (readMap_iff p h f g).mp
  intro a
  obtain ⟨A,hA⟩ := represent_mapping p h a
  exact ⟨classOf p (endpoint p A),(readClass_endpoint p h A).trans hA⟩

def classEquiv : SphereClasses p ≃* MappingClass p h where
  toEquiv := Equiv.ofBijective _ (readClass_bijective p h)
  map_mul' a b := by
    induction a,b using Quotient.inductionOn₂ with
    | _ f g => exact readMap_mul p h f g

variable (y : Special.SL (Fin p.length))

def identify : GroupAt p h y ≃* SphereClasses p :=
  (compare p h y).trans (classEquiv p h).symm

theorem identify_push {π : young p.get} (A : Representative p π) :
    identify p h y (framedSpherePush p h y (diskElement p A)) = classOf p (endpoint p A) := by
  rw [identify,MulEquiv.trans_apply,compare_representative]
  exact (classEquiv p h).symm_apply_eq.mpr (readClass_endpoint p h A).symm

include h in
theorem geometric_representative (c : SphereClasses p) :
    ∃ (π : young p.get) (A : Representative p π), classOf p (endpoint p A) = c := by
  obtain ⟨A,hA⟩ := represent_mapping p h (classEquiv p h c)
  exact ⟨_,A,(classEquiv p h).injective ((readClass_endpoint p h A).trans hA)⟩

theorem geometric_lift (c : GroupAt p h y) :
    ∃ (π : young p.get) (A : Representative p π),
      framedSpherePush p h y (diskElement p A) = c := by
  obtain ⟨π,A,hA⟩ := geometric_representative p h (identify p h y c)
  exact ⟨π,A,(identify p h y).injective ((identify_push p h y A).trans hA)⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
