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

public import LeanK6.Rigidity.Cohomology.Sphere.IsotopyIndependence
public import LeanK6.Rigidity.Cohomology.Sphere.SphericalFixed
public import LeanK6.Rigidity.Cohomology.Sphere.PuncturedInvariants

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

namespace Pushed

variable {m : ℕ} {x y : Ordered m} {f g : Ambient}

theorem relative_of_null (hm : 3 ≤ m) {a : Path x x} (h : Pushed f a)
    (H : (a.map (affine m).continuous).Homotopic (Path.refl _)) :
    Relative x x f 1 := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨F,h₀,rfl,k⟩ := h
    exact Punctured.from_null k h₀ (Punctured.puncture_null hm a H)

theorem relative_iff (hm : 3 ≤ m) {a b : Path x y} (ha : Pushed f a) (hb : Pushed g b) :
    Relative x y f g ↔
      (a.map (affine m).continuous).Homotopic (b.map (affine m).continuous) := by
  refine ⟨ha.independent hm hb,fun H => (Relative.normalized hb.finish).mpr ?_⟩
  apply (ha.trans hb.inverse).relative_of_null hm
  rw [Path.map_trans,← Path.map_symm]
  exact (homotopic_iff_composite _ _).mp H

end Pushed

variable {α : Type*} {p : List α} (h : 3 ≤ p.length) {g : young p.get}
  {a b : DiskPath p g} {f k : Ambient}

theorem onSphere_iff (ha : Pushed f a) (hb : Pushed k b) :
    (onSphere p h a).Homotopic (onSphere p h b) ↔
      Relative (Special.affineSource p) (relabel g.val (Special.affineSource p)) f k := by
  rw [ha.relative_iff h hb]
  constructor
  · intro H
    exact H.pathCast (base_eq p h).symm
      ((affine_change g.val _).trans (congrArg (changeOrder g.val) (base_eq p h)).symm)
  intro H
  exact H.pathCast (base_eq p h)
    ((congrArg (changeOrder g.val) (base_eq p h)).trans (affine_change g.val _).symm)

theorem mappingElement_iff (A B : Representative p g) :
    mappingElement p h A = mappingElement p h B ↔
      Relative (Special.affineSource p) (relabel g.val (Special.affineSource p))
        (A.sphere 1) (B.sphere 1) := by
  rw [← onSphere_iff h (Pushed.disk A) (Pushed.disk B)]
  constructor
  · intro e
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj e).2)
  intro H
  exact congrArg (fun r => (⟨g,r⟩ : MappingClass p h)) (Quotient.sound H)

theorem disk_equivalence (y : Special.SL (Fin p.length)) (A B : Representative p g) :
    framedSpherePush p h y (diskElement p A) =
        framedSpherePush p h y (diskElement p B) ↔
      Relative (Special.affineSource p) (relabel g.val (Special.affineSource p))
        (A.sphere 1) (B.sphere 1) := by
  rw [← (compare p h y).injective.eq_iff,compare_representative,
    compare_representative,mappingElement_iff]

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
