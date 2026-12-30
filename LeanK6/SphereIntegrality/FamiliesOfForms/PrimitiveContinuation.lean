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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Carry

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {D : Data A} {q : F → E} {s t u : F} {V : Set F}

namespace Data
variable {H J : FieldValues F E} {B : D.Frame q}

variable {a : G → F} {b : F → G} {z : G} {T : FieldValues G E}
variable [FiniteDimensional ℂ E]

theorem pull_value (m : a z ∈ D.locus q) (k : Hol a z) (h : PotentialAt A q H (a z)) :
    PotentialAt A (q ∘ a) (H ∘ a) z := by
  intro w c u
  obtain ⟨i,e⟩ := support_mem.mp u.self_of_nhds
  let v := A.localξ (q (a z)) i ∘ q
  have l : ContinuousAt v (a z) := (localξ_cont (D.mem m.1) i).comp m.2.cont
  have r : ∀ᶠ y in 𝓝 (a z), v y ∈ A.support (q y) := .of_forall fun _ => A.support_self _ _
  have t := ((split m).comp k).split.eq (l.comp k.cont) c (k.cont.eventually r) u
    ((A.localξ_self _ _).trans e)
  rw [← t.self_of_nhds,fderiv_comp _ m.2.diff k.diff]
  exact ((h v l r).comp z k.diff.hasFDerivAt).congr_of_eventuallyEq
    (t.mono fun y d => congrArg (H (a y)) d.symm)

omit [FiniteDimensional ℂ E] in
theorem Frame.change_along (m : a z ∈ B.U) (k : Hol a z)
    (h : ∀ᶠ y in 𝓝 z, PotentialAt A (q ∘ a) T y) (i : B.ι) :
    ∀ᶠ y in 𝓝 z, T y (B.w i (a y)) - B.f i (a y) = T z (B.w i (a z)) - B.f i (a z) := by
  have v := k.cont.eventually (B.op.eventually_mem m)
  refine equal_change_near (f := fun y => T y (B.w i (a y))) (g := B.f i ∘ a)
    (ω := fun y => (B.w i (a y)).comp (fderiv ℂ (q ∘ a) y)) ?_ ?_
  · filter_upwards [h,v,k.near] with y l u p
    exact l (B.w i ∘ a) ((cont u i).comp p.cont) (p.cont.eventually (near u i))
  filter_upwards [v,k] with y u p
  rw [fderiv_comp _ (B.sub u).2.diff p]
  exact (B.diff i _ u).comp y p.hasFDerivAt

def restart (D : Data A) (q : F → E) (a : G → F) (b : F → G) (T : FieldValues G E) :
    FieldValues F E := fun y => D.carry q (fun _ => T (b y)) (a (b y)) y

def extend (D : Data A) (q : F → E) (c : F → F) (H : FieldValues F E) :
    FieldValues F E := fun y => D.carry q H (c y) y

variable [FiniteDimensional ℂ F]

theorem restart_at (m : segment ℝ (a (b t)) t ⊆ D.locus q) (k : Hol a (b t))
    (c : ContinuousAt b t) (h : ∀ᶠ y in 𝓝 (b t), PotentialAt A (q ∘ a) T y) :
    PotentialAt A q (D.restart q a b T) t := by
  obtain ⟨B,u,v⟩ := frame_segment m
  refine Frame.potential v fun i => ?_
  filter_upwards [B.op.eventually_mem v,(k.cont.comp c).eventually (B.op.eventually_mem u),
    c.eventually (Frame.change_along u k h i)] with y r s j
  change a (b y) ∈ B.U at s
  simp only [restart,Frame.carry s r,Frame.carry u v]
  linear_combination j

theorem extend_at {c : F → F} (m : segment ℝ (c t) t ⊆ D.locus q) (k : ContinuousAt c t)
    (h : ∀ᶠ y in 𝓝 (c t), PotentialAt A q H y) :
    PotentialAt A q (D.extend q c H) t := by
  obtain ⟨B,u,v⟩ := frame_segment m
  refine Frame.potential v fun i => ?_
  filter_upwards [B.op.eventually_mem v,k.eventually (B.op.eventually_mem u),
    k.eventually (Frame.constant u h i)] with y r s j
  simp only [extend,Frame.carry s r,Frame.carry u v]
  linear_combination j

theorem extend_eq {c : F → F} (m : segment ℝ (c t) t ⊆ D.locus q)
    (h : ∀ y ∈ segment ℝ (c t) t, PotentialAt A q H y)
    {w : FormSpace E} (k : w ∈ A.support (q t)) :
    D.extend q c H t w = H t w := carry_eq m h k

omit [NormedSpace ℂ G] in
theorem stable {z : G} {c b : G → F} (h : segment ℝ (b z) (c z) ⊆ D.locus q)
    (l : ContinuousAt b z) (r : ContinuousAt c z) :
    ∀ᶠ w in 𝓝 z, segment ℝ (b w) (c w) ⊆ D.locus q := by
  obtain ⟨B,u,v⟩ := frame_segment h
  filter_upwards [l.eventually (B.op.eventually_mem u),r.eventually (B.op.eventually_mem v)]
    with w a d using (B.cv.segment_subset a d).trans B.sub

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
