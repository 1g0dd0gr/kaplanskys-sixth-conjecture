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

public import LeanK6.Rigidity.ResolutionOfPairs.Sphere.PuncturedCharts

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open SNC

namespace Branch

section
variable {M : Type} {F : Type*} [TopologicalSpace F]
  (z : Poly M true × F) (i : M)

def sweep : C(Hole,Poly M true × F) :=
  ⟨fun t => (fun k => if k=i then t else z.1 k,z.2),
    (continuous_pi fun k => by
      by_cases h : k=i <;> simp only [h,↓reduceIte] <;>
        first | exact continuous_id | exact continuous_const).prodMk continuous_const⟩

def fill : C(Disk,Poly M false × F) :=
  ⟨fun t => (fun k => if k=i then t else diskOfHole (z.1 k),z.2),
    (continuous_pi fun k => by
      by_cases h : k=i <;> simp only [h,↓reduceIte] <;>
        first | exact continuous_id | exact continuous_const).prodMk continuous_const⟩

theorem restrict (t : Hole) :
    fill z i (diskOfHole t) = tangentForget M (sweep z i t) := by
  refine Prod.ext ?_ rfl
  funext k
  change (if k=i then diskOfHole t else diskOfHole (z.1 k)) =
    diskOfHole (if k=i then t else z.1 k)
  split <;> rfl

def origin : Disk := ⟨0,by simp [window]⟩

theorem fill_eq (k : M) (t : Disk) :
    ((fill z i t).1 k).val = if k=i then t.val else (z.1 k).val := by
  change (if k=i then t else diskOfHole (z.1 k)).val = _
  split <;> rfl

theorem transverse (t : ℂ) (ht : t ∈ window false) :
    ((fill z i (extendDisk t)).1 i).val = t := by
  rw [fill_eq,ite_eq_left rfl]
  exact congrArg Subtype.val (extendDisk_coe (⟨t,ht⟩:Disk))

theorem others (k : M) (hk : k ≠ i) (t : Disk) : ((fill z i t).1 k).val ≠ 0 := by
  rw [fill_eq,ite_eq_right hk]
  exact (z.1 k).property.2 rfl

end

section

variable {M : Type} [Fintype M] [Nonempty M] {X Y F : Type*}
  [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {j : C(X,Y)}
  (P : Patch M F j) (i : M)

def divisor : Set Y := P.whole '' {z | (z.1 i).val = 0}

def general : Set Y :=
  P.whole '' ({z | (z.1 i).val = 0} ∩ {z | ∀ k, k ≠ i → (z.1 k).val ≠ 0})

theorem on_divisor (z : Poly M false × F) :
    P.whole z ∈ divisor P i ↔ (z.1 i).val = 0 := by
  constructor
  · rintro ⟨w,hw,e⟩
    exact P.full.injective e ▸ hw
  · exact fun h => ⟨z,h,rfl⟩

theorem on_general (z : Poly M false × F) :
    P.whole z ∈ general P i ↔ (z.1 i).val = 0 ∧ ∀ k, k ≠ i → (z.1 k).val ≠ 0 := by
  constructor
  · rintro ⟨w,hw,e⟩
    exact P.full.injective e ▸ hw
  · exact fun h => ⟨z,h,rfl⟩

theorem general_center (z : Poly M true × F) :
    P.whole (fill z i origin) ∈ general P i := by
  rw [on_general,fill_eq,ite_eq_left rfl]
  exact ⟨rfl,fun k hk => others z i k hk origin⟩

theorem coordinates {y : Y} (hy : y ∈ general P i) :
    ∃ z : Poly M true × F, P.whole (fill z i origin) = y := by
  obtain ⟨x,⟨hi,hk⟩,rfl⟩ := hy
  let q : Poly M true := fun k => if h : k=i then SNC.half
    else ⟨(x.1 k).val,(x.1 k).property.1,fun _ => hk k h⟩
  refine ⟨(q,x.2),congrArg P.whole (Prod.ext ?_ rfl)⟩
  funext k
  apply Subtype.ext
  rw [fill_eq]
  by_cases h : k=i
  · exact (ite_eq_left h).trans (by subst k; exact hi.symm)
  · simp [q,h]

theorem interior (z : Poly M false × F) :
    P.whole z ∈ Set.range j ↔ ∀ k,(z.1 k).val ≠ 0 := by
  rw [←puncture_range]
  refine ⟨P.precise z,?_⟩
  rintro ⟨x,rfl⟩
  exact ⟨P.part x,(P.square x).symm⟩

theorem boundary :
    Set.range P.whole ∩ (Set.range j)ᶜ = ⋃ i, divisor P i := by
  ext y
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    rw [Set.mem_compl_iff,interior] at hz
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    exact Set.mem_iUnion.mpr ⟨i,(on_divisor P i z).mpr hi⟩
  · intro h
    obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨z,rfl⟩,fun h => (interior P z).mp h i hz⟩

theorem disjoint (k : M) (hk : k ≠ i) :
    Disjoint (general P i) (divisor P k) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,⟨_,h⟩,rfl⟩ he
  exact h k hk ((on_divisor P k z).mp he)

end

end Branch

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
