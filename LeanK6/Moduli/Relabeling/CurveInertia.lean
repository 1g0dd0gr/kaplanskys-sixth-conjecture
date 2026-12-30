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

public import LeanK6.Moduli.Relabeling.CurveClutch
public import LeanK6.Moduli.Relabeling.CurveWeights

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

open RootSpace
variable [Fact (2 ≤ m)]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

theorem conjugate_scale {x y : RootCurve m r} {a : x ⟶ x} {b : y ⟶ y} {f : x ⟶ y}
    (h : a ≫ f = f ≫ b) (i : Index m) : a.scale i = b.scale i := by
  apply mul_right_cancel₀ (f.ne i)
  rw [mul_comm (b.scale i)]
  exact congrArg (fun g : x ⟶ y => g.scale i) h

theorem commutes_of_scale {x y : RootCurve m r} {a : x ⟶ x} {b : y ⟶ y}
    (h : ∀ i, a.scale i = b.scale i) (f : x ⟶ y) : a ≫ f = f ≫ b := by
  apply RootCurve.Arrow.ext
  intro i
  change a.scale i * f.scale i = f.scale i * b.scale i
  rw [h,mul_comm]

variable [NeZero r]

theorem relabel_scale (σ : Equiv.Perm (Fin m)) {X : Section (roots m r) O}
    (u : X ⟶ X) (i : Index m) :
    ((evaluateCurve m r).map (((relabel σ r).lift O).map u)).scale (idx σ i) =
      ((evaluateCurve m r).map u).scale i := by
  have h := conjugate_scale ((curveComparison (r:=r) σ).hom.naturality u) (idx σ i)
  refine h.symm.trans ?_
  change ((evaluateCurve m r).map u).scale (idx σ.symm (idx σ i)) = _
  rw [idx_symm]

theorem room_scale {X : Room m r} (g : Room.From X X) (i : Index m) :
    (Room.transfer g).scale i =
      (weightAt hm (reconstruct X.label.proj) (turns m r g.val) i).val.val := by
  have t : Room.exchange g ≫ X.iso = X.iso ≫ Room.transfer g := by
    rw [Room.transfer,Groupoid.inv_eq_inv,IsIso.hom_inv_id_assoc]
  refine (conjugate_scale t i).symm.trans ?_
  change rescale hm X.key X.key X.label.proj i *
    (weightAt hm X.key (turns m r g.val) i).val.val = _
  rw [rescale_self,one_mul,weight_agree hm X.mem (RootCurve.around X.label.proj) _ (Room.projects g)]

theorem reading_scale (X : Gerbe.Reading m r) (u : X.point ⟶ X.point) (i : Index m) :
    ((evaluateCurve m r).map u).scale i =
      (weightAt hm (reconstruct X.room.label.proj) (turns m r (X.encode X u).val) i).val.val :=
  (conjugate_scale (X.commutes X u) i).trans (room_scale _ i)

open Moduli.Grafted
variable {t s a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] (J : Join t s m a)

theorem ambient_scale {x : Pair t s r} (u : Gerbe.output J x ⟶ Gerbe.output J x) (i : Index m) :
    ((evaluateCurve m r).map u).scale i =
      (weightAt hm (reconstruct (clutchPoint J Fact.out x).val)
        (Gerbe.ambientArrow J x x u).val i).val.val :=
  reading_scale (Gerbe.glued J x) u i

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

