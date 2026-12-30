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

public import LeanK6.Rigidity.Cohomology.FreeOpen
public import Mathlib.Order.Zorn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Injective abelian sheaves are flabby. The free abelian sheaf on an open
represents sections there, and inclusions of opens give monomorphisms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 4200
set_option maxRecDepth 5000

variable {X : Type u} [TopologicalSpace X]

def Flabby (F : Sh X) : Prop :=
  ∀ ⦃U V : Opens X⦄ (h : U ≤ V), Function.Surjective (res F h)

theorem res_id (F : Sh X) {U : Opens X} (s : Sec F U) :
    res F le_rfl s = s := by
  change F.obj.map (𝟙 (op U)) s = s
  rw [F.obj.map_id]
  rfl

private theorem freeMap_injective {A B : Type u} (f : A → B) (hf : Function.Injective f) :
    Function.Injective (FreeAddCommGroup.map f) := by
  let l := Function.extend f FreeAddCommGroup.of (fun _ => 0)
  have hl : (FreeAddCommGroup.lift l).comp (FreeAddCommGroup.map f) =
      AddMonoidHom.id (FreeAddCommGroup A) := by
    apply FreeAddCommGroup.lift_ext
    intro x
    change FreeAddCommGroup.lift l (FreeAddCommGroup.map f (FreeAddCommGroup.of x)) =
      FreeAddCommGroup.of x
    rw [FreeAddCommGroup.map_of_apply, FreeAddCommGroup.lift_apply_of]
    exact hf.extend_apply _ _ _
  have h : Function.LeftInverse (FreeAddCommGroup.lift l) (FreeAddCommGroup.map f) :=
    fun x => DFunLike.congr_fun hl x
  exact h.injective

theorem freeOpen_mono {V U : Opens X} (k : V ⟶ U) :
    Mono ((freeOpenFunctor X).map k) := by
  let a := ((Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj
    AddCommGrpCat.free).map (yoneda.map k)
  have h : Mono a := by
    constructor
    intro Z f g he
    apply NatTrans.ext
    funext W
    apply AddCommGrpCat.ext
    intro z
    apply freeMap_injective (fun t : W.unop ⟶ V => t ≫ k) (fun _ _ _ => Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom (congrArg (fun p => p.app W) he) z
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono a

theorem injective_flabby (I : Sh X) [Injective I] : Flabby I := by
  intro U V h s
  let k := (freeOpenFunctor X).map (homOfLE h)
  have : Mono k := freeOpen_mono (homOfLE h)
  let t := (openEquiv U I).symm s
  let u := Injective.factorThru t k
  refine ⟨openEquiv V I u, ?_⟩
  rw [← openEquiv_res]
  change openEquiv U I (k ≫ Injective.factorThru t k) = s
  rw [Injective.comp_factorThru]
  exact Equiv.apply_symm_apply _ _

end LeanK6.PeriodMaps.Sphere.Geo.Derived
