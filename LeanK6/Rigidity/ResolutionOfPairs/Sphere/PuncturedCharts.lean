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

public import LeanK6.Rigidity.Cohomology.Extension.SheafEdge
public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.ProjectiveDiscs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open Topology Set
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : C(X,Y)} {J : Type} [Fintype J] [Nonempty J]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem puncture_range (z : Poly J false × F) :
    z ∈ Set.range (tangentForget J (Z:=F)) ↔ ∀ i, (z.1 i).val ≠ 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    exact fun i => (z.1 i).property.2 rfl
  · intro h
    let q : Poly J true := fun i => ⟨(z.1 i).val,(z.1 i).property.1,fun _ => h i⟩
    refine ⟨(q,z.2),Prod.ext (funext fun i => Subtype.ext rfl) rfl⟩

theorem tangentForget_open : IsOpenEmbedding (tangentForget J (Z:=F)) := by
  have h (i : J) : IsOpenEmbedding (fun x : Hole => (forget J (fun _ => x) i : Disk)) := by
    let E : Hole ≃ₜ {x : Disk // x.val ≠ 0} :=
      { toFun := fun z => ⟨⟨z.val,z.property.1,fun h=>Bool.noConfusion h⟩,z.property.2 rfl⟩
        invFun := fun z => ⟨z.val.val,z.val.property.1,fun _=>z.property⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun z => Subtype.ext (Subtype.ext rfl)
        continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
    exact ((isOpen_ne_fun continuous_subtypeVal continuous_const).isOpenEmbedding_subtypeVal).comp E.isOpenEmbedding
  exact (IsOpenEmbedding.piMap h).prodMap IsOpenEmbedding.id

/-- An open chart with precisely the prescribed interior locus determines both
the compactification chart and its open restriction to the original space. -/
def Patch.ofWhole (jopen : IsOpenEmbedding j) (w : C(Poly J false × F,Y))
    (openw : IsOpenEmbedding w)
    (geometry : ∀ z, w z ∈ Set.range j ↔ ∀ i, (z.1 i).val ≠ 0) :
    Patch J F j := by
  let v : Poly J true × F → X := fun z =>
    ((geometry (tangentForget J z)).mpr ((puncture_range _).mp ⟨z,rfl⟩)).choose
  have sq (z : Poly J true × F) : j (v z) = w (tangentForget J z) :=
    ((geometry (tangentForget J z)).mpr ((puncture_range _).mp ⟨z,rfl⟩)).choose_spec
  have vOpen : IsOpenEmbedding v := by
    apply ((IsOpenEmbedding.of_comp_iff v jopen).mp ?_)
    have eq : j ∘ v = w ∘ tangentForget J := funext sq
    rw [eq]
    exact openw.comp tangentForget_open
  exact ⟨w,⟨v,vOpen.continuous⟩,openw,vOpen,fun z=>(sq z).symm,
    fun z h => (puncture_range z).mpr ((geometry z).mp h)⟩

def tangentUnit : ℂ ≃ₜ Disk :=
  Homeomorph.unitBall.trans (Homeomorph.setCongr (by
    ext z
    simp [window,Metric.mem_ball,dist_zero_right]))

@[simp] theorem tangentUnit_zero : (tangentUnit 0).val = 0 :=
  Homeomorph.coe_unitBall_apply_zero

def tangentUnits (J : Type) : (J → ℂ) ≃ₜ Poly J false :=
  Homeomorph.piCongrRight (fun _ => tangentUnit)

@[simp] theorem tangentUnits_zero (J : Type) (i : J) : (tangentUnits J 0 i).val = 0 :=
  tangentUnit_zero

theorem prod_ball_iff {c t : ℕ} (z : (Fin c→ℂ) × (Fin t→ℂ)) :
    z ∈ Metric.ball 0 1 ↔ (∀ i, ‖z.1 i‖ < 1) ∧ (∀ i, ‖z.2 i‖ < 1) := by
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,
    pi_norm_lt_iff zero_lt_one,pi_norm_lt_iff zero_lt_one]

def ballReparam (c t : ℕ) :
    Poly (Fin c) false × (Fin t→ℂ) ≃ₜ (Metric.ball (0 : (Fin c→ℂ) × (Fin t→ℂ)) 1) where
  toFun z := ⟨(fun i=>(z.1 i).val,fun i=>(tangentUnits (Fin t) z.2 i).val),
    (prod_ball_iff _).mpr ⟨fun i=>(z.1 i).property.1,fun i=>(tangentUnits (Fin t) z.2 i).property.1⟩⟩
  invFun z :=
    ((fun i=>⟨z.val.1 i,((prod_ball_iff _).mp z.property).1 i,fun e=>Bool.noConfusion e⟩),
     (tangentUnits (Fin t)).symm
       (fun i=>⟨z.val.2 i,((prod_ball_iff _).mp z.property).2 i,fun e=>Bool.noConfusion e⟩))
  left_inv z := Prod.ext (funext fun _=>Subtype.ext rfl)
    ((tangentUnits (Fin t)).symm_apply_apply z.2)
  right_inv z := Subtype.ext (Prod.ext rfl (funext fun i=>
    congrArg (fun f : Poly (Fin t) false => (f i).val)
      ((tangentUnits (Fin t)).apply_symm_apply _)))
  continuous_toFun :=
    ((continuous_pi fun i=>continuous_subtypeVal.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i=>continuous_subtypeVal.comp ((continuous_apply i).comp
      ((tangentUnits (Fin t)).continuous.comp continuous_snd)))).subtype_mk _
  continuous_invFun := by
    let Z := (Metric.ball (0 : (Fin c→ℂ) × (Fin t→ℂ)) 1)
    have h₁ (i : Fin c) : Continuous (fun z : Z => z.val.1 i) :=
      ((continuous_apply i).comp continuous_fst).comp continuous_subtypeVal
    have h₂ (i : Fin t) : Continuous (fun z : Z => z.val.2 i) :=
      ((continuous_apply i).comp continuous_snd).comp continuous_subtypeVal
    have A : Continuous (fun z : Z => fun i : Fin c =>
        (⟨z.val.1 i,((prod_ball_iff _).mp z.property).1 i,fun e=>Bool.noConfusion e⟩ : Disk)) :=
      continuous_pi fun i => (h₁ i).subtype_mk _
    have B : Continuous (fun z : Z => fun i : Fin t =>
        (⟨z.val.2 i,((prod_ball_iff _).mp z.property).2 i,fun e=>Bool.noConfusion e⟩ : Disk)) :=
      continuous_pi fun i => (h₂ i).subtype_mk _
    exact A.prodMk ((tangentUnits (Fin t)).symm.continuous.comp B)

theorem ballReparam_zero (c t : ℕ) :
    (ballReparam c t (fun _=>⟨0,by simp [window]⟩,0)).val = 0 := by
  apply Prod.ext
  · rfl
  · exact funext (tangentUnits_zero _)

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
