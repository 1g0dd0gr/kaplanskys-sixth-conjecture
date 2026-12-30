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

public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveOrder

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

section Transport
variable {P X Y : Type} [Group P] [TopologicalSpace X] [TopologicalSpace Y]
  (A : Action P X) (B : Action P Y) (e : X ≃ₜ Y)
  (he : ∀ g x, e (A.move g x) = B.move g (e x)) (x : X)

def inverseRoute (g : P) (b : Path (e x) (B.move g (e x))) : Path x (A.move g x) :=
  (b.map e.symm.continuous).cast (e.symm_apply_apply x).symm
    (e.eq_symm_apply.mpr (he g x))

theorem push_bijective : Function.Bijective
    (pushRoute A B ⟨e,e.continuous⟩ he x) := by
  constructor
  · rintro ⟨g,a⟩ ⟨h,b⟩ eq
    have gh : g = h := congrArg Sigma.fst eq
    subst h
    induction a,b using Quotient.inductionOn₂
    rename_i a b
    rw [pushRoute_mk,pushRoute_mk] at eq
    have hp : ((a.map e.continuous).cast rfl (he g x).symm).Homotopic
        ((b.map e.continuous).cast rfl (he g x).symm) :=
      Quotient.exact (eq_of_heq (Sigma.mk.inj eq).2)
    have r := (hp.map ⟨e.symm,e.symm.continuous⟩).pathCast
      (e.symm_apply_apply x).symm (e.eq_symm_apply.mpr (he g x))
    have back (v : Path x (A.move g x)) :
        inverseRoute A B e he x g ((v.map e.continuous).cast rfl (he g x).symm) = v :=
      Path.ext (funext fun t => e.symm_apply_apply (v t))
    change (inverseRoute A B e he x g _).Homotopic (inverseRoute A B e he x g _) at r
    rw [back,back] at r
    exact congrArg (fun q => (⟨g,q⟩ : A.Routes x)) (Quotient.sound r)
  · apply pushRoute_surjective
    intro g b
    refine ⟨inverseRoute A B e he x g b,?_⟩
    have hb : ((inverseRoute A B e he x g b).map e.continuous).cast rfl
        (he g x).symm = b := Path.ext (funext fun t => e.apply_symm_apply (b t))
    change Path.Homotopic (((inverseRoute A B e he x g b).map e.continuous).cast rfl (he g x).symm) b
    rw [hb]

def routeEquiv : A.Routes x ≃* B.Routes (e x) where
  toEquiv := Equiv.ofBijective _ (push_bijective A B e he x)
  map_mul' a b := pushRoute_mul A B ⟨e,e.continuous⟩ he x a b

theorem routeEquiv_mk (g : P) (a : Path x (A.move g x)) :
    routeEquiv A B e he x ⟨g,Quotient.mk _ a⟩ =
      ⟨g,Quotient.mk _ ((a.map e.continuous).cast rfl (he g x).symm)⟩ :=
  pushRoute_mk A B ⟨e,e.continuous⟩ he x g a

end Transport

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

def action : Action (young p.get) (Homogeneous p.length) where
  move g := changeOrder g.val
  one := reindex_one
  mul g t := reindex_mul g.val t.val

def base : Homogeneous p.length :=
  (byLength p.length h).model.symm
    ((byLength p.length h).normalize (Special.affineSource p))

theorem base_eq : base p h = affine p.length (Special.affineSource p) :=
  model_symm_affine h _

abbrev MappingClass := (action p).Routes (base p h)

abbrev GroupAt := FundamentalGroup (SphereSpace p h) (sphereBase p h y)

def compare : GroupAt p h y ≃* MappingClass p h :=
  (Special.endpoint (young p.get) (lengthAction p h)
    ((byLength p.length h).normalize (Special.affineSource p)) y).trans
    (routeEquiv (lengthAction p h) (action p) (byLength p.length h).model.symm
      (fun g => model_symm_equivariant h g.val) _)

abbrev DiskPath (g : young p.get) :=
  Path (Special.affineSource p) (relabel g.val (Special.affineSource p))

def disk {g : young p.get} (a : DiskPath p g) : FramedLifts.Γ p :=
  close (FramedLifts.deck p) (Special.affineSource p) ⟨g,Quotient.mk _ a⟩

def onSphere {g : young p.get} (a : DiskPath p g) :
    Path (base p h) ((action p).move g (base p h)) :=
  (a.map (affine p.length).continuous).cast (base_eq p h)
    ((congrArg (changeOrder g.val) (base_eq p h)).trans (affine_change g.val _).symm)

theorem compare_disk (g : young p.get) (a : DiskPath p g) :
    compare p h y (framedSpherePush p h y (disk p a)) =
      ⟨g,Quotient.mk _ (onSphere p h a)⟩ := by
  let u := (byLength p.length h).normalize
  have hu : ∀ (g : young p.get) x, u (relabel g.val x) = (lengthAction p h).move g (u x) :=
    fun g => (byLength p.length h).equivariant g.val
  rw [compare,MulEquiv.trans_apply]
  change routeEquiv _ _ _ _ _ (Special.endpoint _ _ _ _
    (Special.affine_push p _ u hu _ (close _ _ _))) = _
  rw [Special.affine_push_tracks,routeEquiv_mk]
  apply congrArg (fun c => (⟨g,Quotient.mk _ c⟩ : MappingClass p h))
  apply Path.ext
  exact funext fun t => model_symm_affine h (a t)

theorem affine_lift (g : young p.get)
    (c : Path (base p h) ((action p).move g (base p h))) :
    ∃ a : DiskPath p g, (onSphere p h a).Homotopic c := by
  let U := byLength p.length h
  have last : U.model ((action p).move g (base p h)) =
      U.normalize (relabel g.val (Special.affineSource p)) := by
    rw [base_eq]
    change (byLength p.length h).model (changeOrder g.val _) = _
    rw [← affine_change,model_affine]
  obtain ⟨a,ha⟩ := Special.joined_lift U.normalize U.fibres U.lifts
    (c.map U.model.continuous) (Special.affineSource p)
    (relabel g.val (Special.affineSource p)) (U.model.apply_symm_apply _) last
  have hr := (ha.map ⟨U.model.symm,U.model.symm.continuous⟩).pathCast
    (U.model.symm_apply_apply (base p h)).symm
    (U.model.symm_apply_apply ((action p).move g (base p h))).symm
  refine ⟨a,?_⟩
  convert hr using 1
  · exact Path.ext (funext fun t => (model_symm_affine h (a t)).symm)
  · exact Path.ext (funext fun t => (U.model.symm_apply_apply (c t)).symm)

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
