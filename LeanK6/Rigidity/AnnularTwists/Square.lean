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

public import LeanK6.Rigidity.AnnularTwists.Winding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude
open Punctures

namespace Index

abbrev ClearBox (F : I × I → ℂ) := Continuous F ∧ ∀ q, F q ≠ 0

theorem square {F : I × I → ℂ} (hF : ClearBox F) :
    ind (fun t => F (0,t)) + ind (fun s => F (s,1)) =
      ind (fun s => F (s,0)) + ind (fun t => F (1,t)) := by
  let H : C(I × I,Needle) := ⟨fun q => ⟨F q,hF.2 q⟩,hF.1.subtype_mk _⟩
  let t : Path (0:I) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩
  let b := (Path.refl (0:I)).prod t
  let c := t.prod (Path.refl (1:I))
  let f := t.prod (Path.refl (0:I))
  let g := (Path.refl (1:I)).prod t
  have s := (Path.Homotopy.reflTrans t).trans (Path.Homotopy.transRefl t).symm
  have h : (b.trans c).Homotopy (f.trans g) :=
    (Path.Homotopic.prodHomotopy s s.symm).cast (Path.trans_prod_eq_prod_trans _ _ _ _).symm
      (Path.trans_prod_eq_prod_trans _ _ _ _).symm
  have k : over ((b.trans c).map H.continuous) = over ((f.trans g).map H.continuous) :=
    congrArg (fun a : Multiplicative ℤ => (a⁻¹).toAdd) (charts.hom (h.map H))
  rw [Path.map_trans,Path.map_trans,trans,trans,← ind_path,← ind_path,← ind_path,← ind_path] at k
  exact k

variable {f g : I → ℂ} {F : I × I → ℂ}

theorem hom (hF : ClearBox F) (loops : ∀ s, F (s,0) = F (s,1))
    (l : ∀ t, F (0,t) = f t) (r : ∀ t, F (1,t) = g t) :
    ind f = ind g := by
  have h := square hF
  rw [funext l,funext r,funext loops] at h
  omega

theorem stem (x : Needle) : Nonempty (Path one.upper x) := by
  obtain ⟨i,hi⟩ := one.cov x
  exact ⟨(one.accessible i x hi).somePath⟩

theorem scale {z : ℂ} (hz : z ≠ 0) (hf : Good f) (e : f 0 = f 1) :
    ind (fun t => z * f t) = ind f := by
  obtain ⟨p⟩ := stem ⟨z,hz⟩
  obtain ⟨q⟩ := stem ⟨1,one_ne_zero⟩
  let a := p.symm.trans q
  apply hom (F:=fun s => (a s.1).val * f s.2)
  · exact ⟨((continuous_subtypeVal.comp a.continuous).comp continuous_fst).mul
      (hf.1.comp continuous_snd),fun s => mul_ne_zero (a s.1).property (hf.2 _)⟩
  · intro s
    rw [e]
  · intro t
    rw [a.source]
  intro t
  rw [a.target]
  exact one_mul _

end Index

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
