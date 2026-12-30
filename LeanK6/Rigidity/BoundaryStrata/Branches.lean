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

public import LeanK6.Rigidity.BoundaryStrata.Sheets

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

open CategoryTheory.Sigma
open scoped Coproduct

theorem no_exchange {u v : (divisor e r).Obj} (f : u ⟶ v) : u.1 = v.1 := by
  cases f
  rfl

theorem faithful {u v : (divisor e r).Obj} (f g : u ⟶ v)
    (h : (projection e r).base.map f = (projection e r).base.map g) : f = g := by
  cases f with
  | @mk i x y f =>
    cases g with
    | mk g =>
      exact congrArg (SigmaHom.mk (C:=fun j => (components e r j).Obj) (i:=i))
        (show f = g from Subtype.ext (congrArg (fun g : (projection e r).base.obj ⟨i,x⟩ ⟶
          (projection e r).base.obj ⟨i,y⟩ => g.val) h))

theorem lift_iff {u v : (divisor e r).Obj}
    (g : (projection e r).base.obj u ⟶ (projection e r).base.obj v) :
    (∃! f : u ⟶ v, (projection e r).base.map f = g) ↔ u.1 = v.1 := by
  constructor
  · rintro ⟨f,-,-⟩
    exact no_exchange e f
  rcases u with ⟨i,p⟩
  rcases v with ⟨j,q⟩
  change i = j → _
  rintro rfl
  let x : p ⟶ q := ⟨g.val,Subtype.ext g.property⟩
  let f : (⟨i,p⟩ : (divisor e r).Obj) ⟶ ⟨i,q⟩ :=
    SigmaHom.mk (C:=fun j => (components e r j).Obj) (i:=i) x
  have hf : (projection e r).base.map f = g := Subtype.ext rfl
  exact ⟨f,hf,fun l hl => faithful e _ _ (hl.trans hf.symm)⟩

variable {x : Stable m r} {C : Moduli.Tree m} (c : Moduli.Chart C x)

abbrev branch (p : Planes c) := (coordinates e hm c p).val

theorem lift_branch {p q : Planes c}
    (g : (projection e r).base.obj (branch e hm c p) ⟶
         (projection e r).base.obj (branch e hm c q)) :
    (∃! f : branch e hm c p ⟶ branch e hm c q, (projection e r).base.map f = g) ↔
      p.1 = q.1 := by
  rw [lift_iff]
  exact (selector_injective e).eq_iff

theorem flag_iff (a : C.Flags r) (p q : Planes c) :
    rotate (C.includeFlags r hm a) ((projection e r).base.obj (branch e hm c q)).val =
      ((projection e r).base.obj (branch e hm c p)).val ↔
    Moduli.Chart.adjust a q.2.val.val = p.2.val.val := by
  let y := (c.param hm).symm q.2.val
  let z := (c.param hm).symm p.2.val
  let w : c.U := ⟨rotate (C.includeFlags r hm a) y.val,
    c.stable _ (c.include_fix hm a) _ y.property⟩
  have u : (c.param hm w).val = Moduli.Chart.adjust a q.2.val.val := by
    change (c.param hm ⟨rotate _ ((c.param hm).symm q.2.val).val,_⟩).val = _
    rw [c.param_equivariant,Homeomorph.apply_symm_apply]
  change w.val = z.val ↔ _
  rw [← u,← Subtype.ext_iff,← Subtype.ext_iff,← (c.param hm).injective.eq_iff]
  exact congrArg (fun x => c.param hm w = x) ((c.param hm).apply_symm_apply p.2.val) |>.to_iff

theorem branch_arrow {p q : Planes c} (f : branch e hm c p ⟶ branch e hm c q) :
    p.1 = q.1 ∧ ∃! a : C.Flags r, C.includeFlags r hm a =
      ((projection e r).base.map f).val ∧ Moduli.Chart.adjust a q.2.val.val = p.2.val.val := by
  let g := (projection e r).base.map f
  have t : ((projection e r).base.obj (branch e hm c p)).val ∈ c.K :=
    c.sub (coordinates e hm c p).property
  have h : rotate g.val ((projection e r).base.obj (branch e hm c q)).val =
      ((projection e r).base.obj (branch e hm c p)).val := g.property
  have fix := c.separate g.val _ (c.sub (coordinates e hm c q).property) (h.symm ▸ t)
  obtain ⟨a,ha⟩ := c.include_onto hm g.val fix
  refine ⟨(selector_injective e) (no_exchange e f),a,⟨ha,?_⟩,
    fun _ b => Moduli.Tree.include_injective hm (b.1.trans ha.symm)⟩
  rw [← flag_iff,ha]
  exact h

theorem flag_lift {p q : Planes c} (same : p.1 = q.1)
    (a : C.Flags r) (ha : Moduli.Chart.adjust a q.2.val.val = p.2.val.val) :
    ∃! f : branch e hm c p ⟶ branch e hm c q,
      ((projection e r).base.map f).val = C.includeFlags r hm a := by
  let g : (projection e r).base.obj (branch e hm c p) ⟶
      (projection e r).base.obj (branch e hm c q) :=
    ⟨C.includeFlags r hm a,(flag_iff e hm c a p q).mpr ha⟩
  obtain ⟨f,hf,u⟩ := (lift_branch e hm c g).mpr same
  exact ⟨f,congrArg Subtype.val hf,fun l hl => u l (Subtype.ext hl)⟩

end LeanK6.Divisibility.RootForms.Normalization
end
