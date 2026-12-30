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

public import LeanK6.Rigidity.BoundaryStrata.Nodes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Normalization
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold Cochain Canonical Harmonic
open Moduli.Partitions Moduli.Grafted
open LeanK6.PeriodMaps.Sphere.Geo
open scoped CategoryTheory.Prod
open scoped Classical

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)

def arc (p q : Labelled m r) : rootPoint p.proj ⟶ rootPoint q.proj :=
  (root_paths hm p q).symm 1

theorem arc_label (p q : Labelled m r) :
    root_paths hm p q (arc hm p q) = 1 :=
  (root_paths hm p q).apply_symm_apply _

theorem transported (p q : Labelled m r) (g : rootPoint q.proj ⟶ rootPoint q.proj) :
    root_loops hm p (arc hm p q ≫ g ≫ Groupoid.inv (arc hm p q)) = root_loops hm q g := by
  have e : (arc hm p q ≫ g ≫ Groupoid.inv (arc hm p q)) ≫ arc hm p q = arc hm p q ≫ g := by
    simp only [Category.assoc,Groupoid.inv_comp,Category.comp_id]
  have a := congrArg (root_paths hm p q) e
  rw [root_paths_comp hm p p q _ (arc hm p q),root_paths_comp hm p q q (arc hm p q) g,
    arc_label,mul_one,one_mul] at a
  exact a

def based (p : Labelled m r) := (root_loops hm p).symm.toMonoidHom

theorem compare_loops (p : Labelled m r) (x : Sources e d r) (g : point e d x ⟶ point e d x) :
    faceIncl e d (based hm p) (loops e d hm x g) = based hm p (includeLoops e d hm x g) := by
  obtain ⟨u,rfl⟩ := RootComparison.Etale.Gerbe.Partitions.clutch_onto e d hm x g
  have h := DFunLike.congr_fun (RootComparison.Etale.Gerbe.Partitions.loop_map e d hm x) u
  have k := DFunLike.congr_fun (inclusion_clutch e d hm x) u
  rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom] at h
  rw [MonoidHom.comp_apply] at k
  rw [h,k,faceIncl_clutch]

theorem formula (p : Labelled m r) (x : Sources e d r) (g : point e d x ⟶ point e d x) :
    let δ := arc hm p (faceLift e d x.1 x.2)
    faceIncl e d (based hm p) (loops e d hm x g) =
      δ ≫ (inclusion e d r).map g ≫ Groupoid.inv δ := by
  intro δ
  rw [compare_loops]
  apply (root_loops hm p).injective
  rw [based,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  exact (transported hm p (faceLift e d x.1 x.2) ((inclusion e d r).map g)).symm

theorem restrict_zero (p : Labelled m r) (x : Sources e d r)
    (E : LocalSystem (rootAtlas m r).Orb) (a : E.H) (h : E.pullH (inclusion e d r) a = 0) :
    Cochain.restrict (E.monodromy (rootPoint p.proj)) (faceIncl e d (based hm p))
      (E.loopH (rootPoint p.proj) a) = 0 := by
  obtain ⟨z,rfl⟩ := E.class_surjective a
  let τ := E.monodromy (rootPoint p.proj)
  let t := Cochain.rep τ (E.loopZ (rootPoint p.proj) z)
  let I := inclusion e d r
  let b := point e d x
  let δ := arc hm p (faceLift e d x.1 x.2)
  obtain ⟨f,hf⟩ := ((E.pull I).class_zero (E.pullZ I z)).mp h
  apply (restriction_zero t (faceIncl e d (based hm p))).mpr
  refine (Period.principal_iff _).mpr ⟨E.affine z δ (f b),?_⟩
  intro g
  obtain ⟨u,rfl⟩ := (loops e d hm x).surjective g
  change E.affine z (faceIncl e d (based hm p) (loops e d hm x u)) (E.affine z δ (f b)) = _
  have w : E.affine z (I.map u) (f b) = f b := hf b b u
  rw [formula]
  change E.affine z (δ ≫ I.map u ≫ Groupoid.inv δ) (E.affine z δ (f b)) = _
  rw [E.affine_comp,E.affine_comp,← E.affine_comp z (Groupoid.inv δ),
    Groupoid.inv_comp,E.affine_id,w]

end LeanK6.Divisibility.RootForms.Normalization
end
