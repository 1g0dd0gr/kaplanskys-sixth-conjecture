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

public import LeanK6.Rigidity.BoundaryStrata.Divisor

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

section
open scoped Coproduct
open CategoryTheory.Sigma
variable {ι : Type} (A : ι → Atlas) {B : Atlas} (F : ∀ i, Atlas.Map (A i) B)

def assembleMap : Atlas.Map (Coproduct.atlas A) B where
  base := CategoryTheory.Sigma.desc (C := fun i => (A i).Obj) (fun i => (F i).base)
  objects := continuous_sigma fun i => (F i).objects
  arrows := by
    let f : Coproduct.Arrows A → Orbifold.Arrow B.Obj := fun z =>
      ⟨_,_,(F z.1).base.map z.2.hom⟩
    have hf : Continuous f := continuous_sigma fun i => (F i).arrows
    let g := CategoryTheory.Sigma.desc (C := fun i => (A i).Obj) (fun i => (F i).base)
    have h : (fun u : Orbifold.Arrow (Coproduct.atlas A).Obj =>
        (⟨_,_,g.map u.hom⟩ : Orbifold.Arrow B.Obj)) = f ∘ Coproduct.unpack A := by
      funext u
      rcases u with ⟨_,_,u⟩
      cases u
      rfl
    rw [h]
    exact hf.comp (Coproduct.continuous_unpack A)

theorem assemble_embed {i : ι} {x y : (A i).Orb} (p : x ⟶ y) :
    (assembleMap A F).induced.map ((Coproduct.embed A i).map p) = (F i).induced.map p := by
  refine (A i).induction (fun {_ _} q => (assembleMap A F).induced.map
      ((Coproduct.embed A i).map q) = (F i).induced.map q) ?_ ?_ ?_ p
  · intro u v q
    rw [(Coproduct.inclusion A i).map_segment,(assembleMap A F).map_segment,
      (F i).map_segment,← Path.Homotopic.Quotient.map_comp]
    rfl
  · intro u v g
    rw [(Coproduct.inclusion A i).map_jump,(assembleMap A F).map_jump,(F i).map_jump]
    rfl
  intro u v w p q hp hq
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp,hp,hq]

theorem assemble_eq :
    (assembleMap A F).induced = Coproduct.combine A (fun i => (F i).induced) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y p => ?_
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  obtain ⟨i,u,rfl⟩ := Coproduct.all_objects A x
  obtain ⟨j,v,rfl⟩ := Coproduct.all_objects A y
  obtain rfl := Coproduct.same_index A p
  obtain ⟨q,rfl⟩ := (Coproduct.embed A i).map_surjective p
  rw [assemble_embed]
  exact (congrArg (CategoryTheory.Sigma.desc (fun i => (F i).induced)).map
    (Coproduct.split_embed A q)).symm

end

def projection (r : ℕ) [NeZero r] : Atlas.Map (divisor e r) (rootAtlas m r) :=
  assembleMap (components e r) (fun j => (Partitions.cut e j).ambient r)

theorem projection_induced : (projection e r).induced = normalize e r :=
  assemble_eq (components e r) (fun j => (Partitions.cut e j).ambient r)

theorem projection_points (y : (divisor e r).Obj) :
    ((projection e r).base.obj y).val = forgetNode e y := rfl

end LeanK6.Divisibility.RootForms.Normalization
end
