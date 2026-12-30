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

public import LeanK6.Moduli.MarkedSpheres.Copies

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Copies

variable {A B : Cover} (f : Cover.Map A B) (ab : ∀ g h : B.group, g*h = h*g)

def enlarge : Cover.Map (cover B.group A) B where
  hom :=
    { toFun u := u.1 * f.hom u.2
      map_one' := (congrArg (fun x => (1 : B.group) * x) (map_one f.hom)).trans (one_mul _)
      map_mul' := fun u v => by
        change u.1 * v.1 * f.hom (u.2 * v.2) = u.1 * f.hom u.2 * (v.1 * f.hom v.2)
        rw [map_mul,mul_assoc,← mul_assoc v.1,ab v.1 (f.hom u.2),mul_assoc, mul_assoc] }
  map x := x.1 • f.map x.2
  equiv u x := by
    suffices ∀ a b : B.group, (a * b) • f.map (u.2 • x.2) =
        (a * f.hom u.2) • b • f.map x.2 from this u.1 x.1
    intro a b
    rw [f.equiv,← mul_smul,← mul_smul,mul_assoc,mul_assoc,ab b]

theorem slide {x y : A.space} {a b g : B.group} :
    g • b • f.map y = a • f.map x ↔ (a⁻¹ * (g * b)) • f.map y = f.map x := by
  rw [mul_smul,mul_smul,inv_smul_eq_iff]

theorem enlarge_hom
    (lift : ∀ x y (g : B.group), g • f.map y = f.map x → ∃! u : A.group, f.hom u = g ∧ u • y = x)
    (x y : (cover B.group A).space) (g : B.group)
    (e : g • (enlarge f ab).map y = (enlarge f ab).map x) :
    ∃! u : (cover B.group A).group,
      (enlarge f ab).hom u = g ∧ u • y = x := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  obtain ⟨u,⟨h,d⟩,uniq⟩ := lift x y (a⁻¹ * (g * b)) ((slide f).mp e)
  refine ⟨(a*b⁻¹,u),⟨?_,Prod.ext (inv_mul_cancel_right _ _) d⟩,?_⟩
  · change a*b⁻¹*f.hom u = g
    rw [h,ab a (b⁻¹),mul_assoc,mul_inv_cancel_left,ab g b,inv_mul_cancel_left]
  rintro ⟨k,v⟩ ⟨l,w⟩
  have c : k * b = a := congrArg Prod.fst w
  have s : k * f.hom v = g := l
  refine Prod.ext (show k = a*b⁻¹ by rw [← c,mul_inv_cancel_right])
    (uniq v ⟨?_,congrArg Prod.snd w⟩)
  rw [← s,← c,mul_assoc k,ab (f.hom v) b,← mul_assoc k,inv_mul_cancel_left]

end Copies

end LeanK6.Divisibility.Moduli
end
