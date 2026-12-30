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

public import LeanK6.Rigidity.BoundaryRestriction

@[expose] public section
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Family
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators InvariantIntegral
open LeanK6.Statements.Boundary
open Module
open scoped TensorProduct
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8100

namespace LeanK6.Divisibility.BoundaryRigidity.Disks
variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {a : J →ₐ[ℂ] Module.End ℂ X} {b : J →ₐ[ℂ] Module.End ℂ Y}
    {q : X →ₗ[ℂ] Y}

structure SectionOf (a : J →ₐ[ℂ] Module.End ℂ X) (b : J →ₐ[ℂ] Module.End ℂ Y)
    (q : X →ₗ[ℂ] Y) where
  back : Y →ₗ[ℂ] X
  eqv : Equivariant b a back
  pass : ∀ x, q (back (q x)) = q x

theorem split_exists [IsSemisimpleRing J] (eqv : Equivariant a b q) :
    Nonempty (SectionOf a b q) := by
  let _ : Module J X := Module.compHom X a.toRingHom
  let _ : Module J Y := Module.compHom Y b.toRingHom
  let g : X →ₗ[J] Y := { toFun := q, map_add' := map_add q, map_smul' := eqv }
  have onto : Function.Surjective g.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := IsSemisimpleModule.lifting_property g.rangeRestrict onto LinearMap.id
  obtain ⟨r,hr⟩ := IsSemisimpleModule.extension_property (LinearMap.range g).subtype
    (Submodule.subtype_injective _) s
  have act (j : J) (y : Y) : r (b j y) = a j (r y) := r.map_smul j y
  let f : Y →ₗ[ℂ] X :=
    { toFun := r
      map_add' := map_add r
      map_smul' := by
        intro c y
        simpa using act (algebraMap ℂ J c) y }
  refine ⟨f,act,fun x => ?_⟩
  have se : r (g x) = s (g.rangeRestrict x) := LinearMap.congr_fun hr (g.rangeRestrict x)
  change g (r (g x)) = g x
  rw [se]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))

variable {Z W : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {c : J →ₐ[ℂ] Module.End ℂ Z} {d : J →ₐ[ℂ] Module.End ℂ W}
  {r : Z →ₗ[ℂ] W}

def SectionOf.tensor (s : SectionOf a b q) (t : SectionOf c d r) :
    SectionOf (pair a c) (pair b d) (TensorProduct.map q r) where
  back := TensorProduct.map s.back t.back
  eqv := pair_map _ _ _ _ _ _ s.eqv t.eqv
  pass x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [TensorProduct.map_tmul,s.pass,t.pass]
    | add _ _ hx hy => simp only [map_add,hx,hy]

def SectionOf.onInvariants (s : SectionOf a b q) (hq : Equivariant a b q) :
    LinearMap.range (q.comp (invSpace a).subtype) →ₗ[ℂ] invSpace a :=
  (s.back.comp (LinearMap.range (q.comp (invSpace a).subtype)).subtype).codRestrict (invSpace a) (by
    rintro ⟨_,x,rfl⟩ j
    change a j (s.back (q x.val)) = _ • s.back (q x.val)
    rw [← s.eqv,← hq,RibbonOperators.inv_apply,map_smul,map_smul])

theorem SectionOf.right (s : SectionOf a b q) (hq : Equivariant a b q)
    (z : LinearMap.range (q.comp (invSpace a).subtype)) :
    (q.comp (invSpace a).subtype).rangeRestrict (s.onInvariants hq z) = z := by
  obtain ⟨_,x,rfl⟩ := z
  exact Subtype.ext (s.pass x.val)

variable {ι : Type} [DecidableEq ι] (C : ι → Label ℂ J) (T : Crossing ℂ J)

def each [IsSemisimpleRing J] (p : List ι) : SectionOf (wordOf C p).act
    (diskAct C T) (single C T p) :=
  (split_exists (single_equiv C T p)).some

def combine [IsSemisimpleRing J] : ∀ m (i : (pieces C T m).index),
    SectionOf ((multiAction C T m).src i) (multiAction C T m).dst ((pieces C T m).q i)
  | 0,i => each C T i
  | m+1,i => (each C T i.1).tensor (combine m i.2)

def block_section [IsSemisimpleRing J] (m : ℕ) (i : (pieces C T m).index) :
    (LinearMap.range (quotientMap C T m i)) →ₗ[ℂ] invSpace ((multiAction C T m).src i) :=
  (combine C T m i).onInvariants ((multiAction C T m).q i)

theorem block_right [IsSemisimpleRing J] (m : ℕ) (i : (pieces C T m).index)
    (v : LinearMap.range (quotientMap C T m i)) :
    (quotientMap C T m i).rangeRestrict (block_section C T m i v) = v :=
  (combine C T m i).right ((multiAction C T m).q i) v

end LeanK6.Divisibility.BoundaryRigidity.Disks
