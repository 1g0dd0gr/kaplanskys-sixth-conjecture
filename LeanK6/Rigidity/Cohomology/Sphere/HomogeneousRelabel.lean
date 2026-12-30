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

public import LeanK6.Rigidity.Cohomology.Sphere.FramedSpherical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Topology

variable {m n : ℕ}

def relabelHom (g : Equiv.Perm (Fin m)) (v : HomFrames m) : HomFrames m :=
  (⟨fun i => V v (g i), ⟨fun i => vec_ne v _, fun _ _ e => wedge_ne v
    (fun z => e (g.injective z))⟩⟩, v.2 ∘ g)

theorem relabelHom_cont (g : Equiv.Perm (Fin m)) : Continuous (relabelHom g) :=
  ((continuous_pi fun i => V_cont (g i)).subtype_mk _).prodMk
    (continuous_pi fun i => (continuous_apply (g i)).comp continuous_snd)

theorem Equivalent.relabel {v w : HomFrames m} (e : Equivalent v w) (g : Equiv.Perm (Fin m)) :
    Equivalent (relabelHom g v) (relabelHom g w) := by
  obtain ⟨M,h,s,hv,hd⟩ := e
  exact ⟨M,h,s ∘ g,fun i => hv (g i),fun i => hd (g i)⟩

def relabelClass (g : Equiv.Perm (Fin m)) : Homogeneous m → Homogeneous m :=
  Quotient.map (relabelHom g) (fun _ _ e => Equivalent.relabel e g)

theorem relabelClass_cont (g : Equiv.Perm (Fin m)) : Continuous (relabelClass g) := by
  apply (@isQuotientMap_quotient_mk' _ _ (homogeneousSetoid m)).continuous_iff.mpr
  exact (@isQuotientMap_quotient_mk' _ _ (homogeneousSetoid m)).continuous.comp (relabelHom_cont g)

theorem relabel_ofAffine (g : Equiv.Perm (Fin m)) (x : Ordered m) :
    relabelHom g (ofAffine x) = ofAffine (FramedLifts.relabel g x) := rfl

theorem relabel_read (g : Equiv.Perm (Fin m)) (M : Fractional) (h : M.det ≠ 0)
    (x : HomDomain (m:=m) M) :
    read M h ⟨relabelHom g x.val,fun i => x.property (g i)⟩ =
      FramedLifts.relabel g (read M h x) := rfl

theorem homNormalize_relabel (cover : PoleCover (n+3)) (g : Equiv.Perm (Fin (n+3)))
    (x : HomFrames (n+3)) :
    homNormalize cover (relabelHom g x) = move g (homNormalize cover x) := by
  let M := Fractional.shift ((cover x).choose)
  have h : M.det ≠ 0 := by simp [M,shift_det]
  let y : HomDomain (m:=n+3) M := ⟨x,(cover x).choose_spec⟩
  let z : HomDomain (m:=n+3) M := ⟨relabelHom g x,fun i => y.property (g i)⟩
  change homNormalize cover z.val = move g (homNormalize cover y.val)
  rw [homNormalize_read cover M h z, homNormalize_read cover M h y, move_norm]
  exact congrArg norm (relabel_read g M h y)

theorem homogeneousHomeo_relabel (cover : PoleCover (n+3)) (g : Equiv.Perm (Fin (n+3)))
    (x : Homogeneous (n+3)) :
    homogeneousHomeo cover (relabelClass g x) = move g (homogeneousHomeo cover x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact homNormalize_relabel cover g x

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
