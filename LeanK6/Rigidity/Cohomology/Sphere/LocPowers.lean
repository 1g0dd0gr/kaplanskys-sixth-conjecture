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

public import LeanK6.Rigidity.Cohomology.Geometry.LocPhase
public import LeanK6.Rigidity.Cohomology.Sphere.Aim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Based change of variables on a punctured plane. The dth-power map sends the class of
each based loop to its dth power.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ}
namespace Latitude
open Atlas Punctures

open Filter
open scoped unitInterval
variable {n : ℕ}

namespace Ramification
open Atlas.PathClasses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {y : Y} {f : X → Y}

def star : Needle := ⟨1,one_ne_zero⟩
def raise (d : ℕ) (z : Needle) : Needle := ⟨z.val^d,pow_ne_zero d z.property⟩
def times (p : Needle × Needle) : Needle := ⟨p.1.val * p.2.val,mul_ne_zero p.1.property p.2.property⟩

theorem raise_cont (d : ℕ) : Continuous (raise d) :=
  (continuous_subtype_val.pow d).subtype_mk _

theorem times_cont : Continuous times :=
  (continuous_fst.subtype_val.mul continuous_snd.subtype_val).subtype_mk _

@[simp] theorem raise_star (d : ℕ) : raise d star = star := Subtype.ext (one_pow _)
@[simp] theorem times_left (z) : times (star,z) = z := Subtype.ext (one_mul _)
@[simp] theorem times_right (z) : times (z,star) = z := Subtype.ext (mul_one _)

theorem times_loop (p q : Path star star) :
    aim times_cont (times_left star) (loop (p.prod q)) = loop p * loop q := by
  let h := (aim times_cont (times_left star)).comp (PathClasses.prod star star).toMonoidHom
  have hp : h (loop p,1) = loop p := by
    change aim times_cont (times_left star) (loop (p.prod (Path.refl star))) = _
    rw [aim_loop]
    congr 1
    exact Path.ext (funext fun t => times_right (p t))
  have hq : h (1,loop q) = loop q := by
    change aim times_cont (times_left star) (loop ((Path.refl star).prod q)) = _
    rw [aim_loop]
    congr 1
    exact Path.ext (funext fun t => times_left (q t))
  change h (loop p,loop q) = _
  rw [show (loop p,loop q) = (loop p,(1 : FundamentalGroup Needle star)) * ((1 : FundamentalGroup Needle star),loop q) from by simp,map_mul,hp,hq]

theorem raise_loop (d : ℕ) (p : Path star star) :
    aim (raise_cont d) (raise_star d) (loop p) = loop p ^ d := by
  induction d with
  | zero =>
    rw [aim_loop,pow_zero,← PathClasses.refl]
    congr 1
  | succ d ih =>
    rw [pow_succ,← ih,aim_loop,aim_loop,← times_loop,aim_loop]
    congr 1

end Ramification
end Latitude
end LeanK6.PeriodMaps.Sphere.Geo
