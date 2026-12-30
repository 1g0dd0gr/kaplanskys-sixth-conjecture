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
public import LeanK6.SphereIntegrality.FamiliesOfForms.LocalPrimitive
public import LeanK6.SphereIntegrality.FamiliesOfForms.Foot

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
open scoped Classical
open Finset Metric Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem avg.hasFDeriv {ι : Type} {x : E} (m : ι → ℕ) (s : Finset ι)
    {f : ι → E → ℂ} {d : ι → FormSpace E} (h : ∀ i ∈ s, HasFDerivAt (f i) (d i) x) :
    HasFDerivAt (fun y => avg m s (fun i => f i y)) (avg m s d) x := by
  exact (HasFDerivAt.fun_sum (u := s) (A := fun i => (m i:ℝ) • f i)
    (A' := fun i => (m i:ℝ) • d i) (fun i hi => (h i hi).const_smul _)).const_smul
    (∑ i ∈ s, (m i:ℝ))⁻¹

theorem avg.tendsto {ι I : Type} {l : Filter I} (m : ι → ℕ) (s : Finset ι)
    {f : ι → I → ℂ} {a : ι → ℂ} (h : ∀ i, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun y => avg m s (fun i => f i y)) l (𝓝 (avg m s a)) := by
  simp only [avg.apply]
  exact (tendsto_finsetSum s fun i _ => (h i).const_smul (m i:ℝ)).const_smul _

namespace FormFamily
variable {A : FormFamily E} {x y p : E}

theorem subfamily_mem {i : A.ι x} {j : A.ι y} :
    j ∈ A.subfamily x i y ↔ A.classOf x y j = i := by simp [subfamily]

theorem subfamily_near (h : x ∈ A.U) :
    ∀ᶠ y in 𝓝 x, ∀ i, (A.subfamily x i y).Nonempty :=
  (first_near h).mono fun _ a i => ⟨_,subfamily_mem.mpr (a i)⟩

theorem mean_tower (h : x ∈ A.U) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ (H : A.Values ℂ) (i : A.ι x),
      A.mean x i H z = avg (A.m y) (A.subfamily x i y) (fun j => A.mean y j H z) := by
  filter_upwards [coherent h,A.op.eventually_mem h] with y e b
  filter_upwards [e,A.group y b] with z q a H i
  exact avg.flatten (A.classOf y z) (by simp only [subfamily_mem,q,implies_true,iff_self])
    (A.pos _) a _

def gradient (A : FormFamily E) (x : E) (i : A.ι x) (y : E) : FormSpace E :=
  avg (A.m y) (A.subfamily x i y) (A.ξ y)

theorem gradient_near (h : x ∈ A.U) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ i, ‖A.gradient x i y - A.ξ x i‖ ≤ ε := by
  filter_upwards [A.near _ h _ e,subfamily_near h] with y k b i
  rw [gradient,← avg.sub_const (A.pos y) (b i)]
  refine avg.norm_le (A.pos y) (b i) fun j l => ?_
  rw [← subfamily_mem.mp l]
  exact (k j).le

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} [FiniteDimensional ℂ E]

theorem mean_deriv (h : x ∈ ball p Z.δ) :
    ∀ᶠ y in 𝓝 x, y ∈ D.good → ∀ i,
      HasFDerivAt (A.mean x i Z.function) (A.gradient x i y) y := by
  filter_upwards [coherent (D.sub (base h)),isOpen_ball.eventually_mem h] with y c l m i
  have d (j : A.ι y) : HasFDerivAt (fun z => Z.H₀ z (A.localξ y j z)) (A.ξ y j) y := by
    have t := base_deriv l m (localξ_cont (D.mem m) j)
      (.of_forall fun z => A.support_self z _)
    rwa [localξ_self] at t
  apply (avg.hasFDeriv (A.m y) (A.subfamily x i y) (f := fun j z => Z.H₀ z (A.localξ y j z))
    (d := A.ξ y) (fun j _ => d j)).congr_of_eventuallyEq
  filter_upwards [c,bij_near m,weight m,reduce m] with z a b w t
  apply avg.reindex (Equiv.ofBijective (A.classOf y z) b) _ w
  · intro j _
    change Z.H₀ z (A.ξ z j) = Z.H₀ z (A.ξ z (A.first y (A.classOf y z j) z))
    rw [t]
  intro j
  rw [subfamily_mem,subfamily_mem,a]
  rfl

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
