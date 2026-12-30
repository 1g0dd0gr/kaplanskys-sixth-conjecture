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

public import LeanK6.Rigidity.AnnularTwists.Turns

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
open Rotate

variable {m : ℕ} {x y : Conf m}

theorem read_same {z w : Conf m} (p : Path x y) (q : Path z w) (h : ∀ t, p t = q t) :
    readOrdered p = readOrdered q :=
  PointCollisions.same_transport _ _ (fun t => congrArg Geo.q (h t))

theorem read_square (H : C(I × I,Conf m)) (a : Path x y) (p : Path x x) (q : Path y y)
    (l : ∀ s, H (0,s) = p s) (r : ∀ s, H (1,s) = q s)
    (d : ∀ s, H (s,0) = a s) (u : ∀ s, H (s,1) = a s) :
    readOrdered p = readOrdered a * readOrdered q * (readOrdered a)⁻¹ := by
  let t : Path (0:I) 1 := ⟨⟨id,continuous_id⟩,rfl,rfl⟩
  let b := (Path.refl (0:I)).prod t
  let c := t.prod (Path.refl (1:I))
  let f := t.prod (Path.refl (0:I))
  let g := (Path.refl (1:I)).prod t
  have s := (Path.Homotopy.reflTrans t).trans (Path.Homotopy.transRefl t).symm
  have h : (b.trans c).Homotopy (f.trans g) :=
    (Path.Homotopic.prodHomotopy s s.symm).cast (Path.trans_prod_eq_prod_trans _ _ _ _).symm
      (Path.trans_prod_eq_prod_trans _ _ _ _).symm
  have k : readOrdered ((b.trans c).map H.continuous) =
      readOrdered ((f.trans g).map H.continuous) :=
    (Sheet.atlas m).hom ((h.map H).map ⟨_,(full m).cont⟩)
  rw [Path.map_trans,Path.map_trans,readOrdered_trans,readOrdered_trans,
    read_same (b.map H.continuous) p l,read_same (c.map H.continuous) a u,
    read_same (f.map H.continuous) a d,read_same (g.map H.continuous) q r] at k
  rw [← k,mul_inv_cancel_right]

variable {U : Set TwoSphere} {G : ℂ → ℂ}

theorem Fixed.relocate (f : Fixed U G) (a : Path x y)
    (e : ∀ t i, ((a t).val i : TwoSphere) ∈ U) (hx : ∀ i, G (x.val i) = x.val i)
    (hy : ∀ i, G (y.val i) = y.val i) :
    readOrdered (f.loop x hx) = readOrdered a * readOrdered (f.loop y hy) * (readOrdered a)⁻¹ := by
  let H : C(I × I,Conf m) := ⟨fun z => f.move z.2 (a z.1),
    f.continuous_move.comp (continuous_snd.prodMk (a.continuous.comp continuous_fst))⟩
  exact read_square H a _ _ (fun s => congrArg (f.move s) a.source)
    (fun s => congrArg (f.move s) a.target) (fun t => f.move_start _)
    (fun t => f.move_end _ (fun i => f.fixed _ (e t i)))

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
