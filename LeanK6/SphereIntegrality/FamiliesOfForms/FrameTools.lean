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
public import LeanK6.SphereIntegrality.FamiliesOfForms.PrimitiveFrame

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
variable {H J : FieldValues F E}
namespace Frame
variable {B : D.Frame q}

theorem has (m : s ∈ B.U) (i : B.ι) : B.w i s ∈ A.support (q s) := B.lab.has i m

theorem cont (m : s ∈ B.U) (i : B.ι) : ContinuousAt (B.w i) s :=
  (B.lab.cont i).continuousAt (B.op.mem_nhds m)

theorem index (m : s ∈ B.U) {w : FormSpace E} (d : w ∈ A.support (q s)) :
    ∃ i, B.w i s = w := (B.lab.mem s m w).mp d

theorem near (m : s ∈ B.U) (i : B.ι) : ∀ᶠ y in 𝓝 s, B.w i y ∈ A.support (q y) :=
  (B.op.eventually_mem m).mono fun _ r => has r i

theorem dg (m : s ∈ B.U) (h : PotentialAt A q H s) (i : B.ι) :
    HasFDerivAt (fun y => H y (B.w i y)) ((B.w i s).comp (fderiv ℂ q s)) s :=
  h _ (cont m i) (near m i)

theorem constant (m : s ∈ B.U) (h : ∀ᶠ y in 𝓝 s, PotentialAt A q H y) (i : B.ι) :
    ∀ᶠ y in 𝓝 s, H y (B.w i y) - B.f i y = H s (B.w i s) - B.f i s :=
  equal_change_near (f := fun y => H y (B.w i y)) (g := B.f i)
    (ω := fun y => (B.w i y).comp (fderiv ℂ q y))
    ((h.and (B.op.eventually_mem m)).mono fun _ a => dg a.2 a.1 i)
    ((B.op.eventually_mem m).mono (B.diff i))

theorem constant_segment (m : s ∈ B.U) (n : t ∈ B.U)
    (h : ∀ y ∈ segment ℝ s t, PotentialAt A q H y) (i : B.ι) :
    H t (B.w i t) - H s (B.w i s) = B.f i t - B.f i s :=
  equal_change (f := fun y => H y (B.w i y)) (g := B.f i) (convex_segment s t)
    (fun _ a => dg (B.cv.segment_subset m n a) (h _ a) i)
    (fun _ a => B.diff i _ (B.cv.segment_subset m n a)) (left_mem_segment ..) (right_mem_segment ..)

variable [FiniteDimensional ℂ E]

theorem follows (m : s ∈ B.U) {a : F → FormSpace E} (c : ContinuousAt a s)
    (t : ∀ᶠ y in 𝓝 s, a y ∈ A.support (q y)) :
    ∃ i, a =ᶠ[𝓝 s] B.w i := by
  obtain ⟨i,e⟩ := index m t.self_of_nhds
  exact ⟨i,(split (B.sub m)).split.eq c (cont m i) t (near m i) e.symm⟩

theorem potential (m : s ∈ B.U) (k : ∀ i,
    ∀ᶠ y in 𝓝 s, H y (B.w i y) - B.f i y = H s (B.w i s) - B.f i s) : PotentialAt A q H s := by
  intro w c d
  obtain ⟨i,e⟩ := follows m c d
  rw [e.self_of_nhds]
  apply ((B.diff i s m).add_const (H s (B.w i s)-B.f i s)).congr_of_eventuallyEq
  filter_upwards [e,k i] with y r n
  simp only [r,← n,add_sub_cancel]

theorem match_on {C : D.Frame q} (m : s ∈ B.U) (l : s ∈ C.U) (n : t ∈ B.U) (p : t ∈ C.U)
    {i : B.ι} {j : C.ι} (e : B.w i s = C.w j s) :
    B.w i t = C.w j t ∧ B.f i t-B.f i s = C.f j t-C.f j s := by
  have w : EqOn (B.w i) (C.w j) (B.U ∩ C.U) := Branches.eqOn
    (fun _ a => split (B.sub a.1)) (B.cv.inter C.cv).isPreconnected
    ((B.lab.cont i).mono inter_subset_left) ((C.lab.cont j).mono inter_subset_right)
    (fun _ a => has a.1 i) (fun _ a => has a.2 j) ⟨m,l⟩ e
  exact ⟨w ⟨n,p⟩,equal_change (B.cv.inter C.cv)
    (fun _ a => B.diff i _ a.1) (fun y a => by rw [w a]; exact C.diff j _ a.2) ⟨m,l⟩ ⟨n,p⟩⟩

end Frame
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
