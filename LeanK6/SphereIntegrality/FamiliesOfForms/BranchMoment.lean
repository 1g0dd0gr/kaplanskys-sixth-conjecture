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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Through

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

def moment (D : Data A) (q : F → E) (H : FieldValues F E) (j : ℕ) (s : F) :=
  A.mixed D.v (fun y i => H s (A.ξ y i)) (q s) j

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
theorem moment_congr (D : Data A) (h : ∀ w ∈ A.support (q s), H s w = J s w) (j : ℕ) :
    D.moment q H j s = D.moment q J j s := by
  unfold moment mixed sums
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply,h _ (A.support_self _ _)]

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
theorem moment_fit (m : q s ∈ D.good) (H : FieldValues F E) {w : FormSpace E}
    (k : w ∈ A.support (q s)) :
    fit D.n (A.purePowers D.v (q s)) (fun j => D.moment q H j s) (w D.v) = D.det (q s)*H s w := by
  obtain ⟨i,rfl⟩ := support_mem.mp k
  exact recover m (fun y j => H s (A.ξ y j)) i

omit [NormedAddCommGroup F] [NormedSpace ℂ F] in
theorem moment_bound {C K : ℝ} (D : Data A) (k : ∀ i, ‖A.ξ (q s) i‖ ≤ K)
    (a : Limited A q H s C) (j : ℕ) :
    ‖D.moment q H j s‖ ≤ (A.rank : ℝ) * (C * (K * ‖D.v‖)^j) := by
  rw [← A.total (q s),Nat.cast_sum,Finset.sum_mul]
  unfold moment mixed sums
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  have u := a _ (A.support_self _ i)
  have v := ((A.ξ (q s) i).le_opNorm D.v).trans
    (mul_le_mul_of_nonneg_right (k i) (norm_nonneg _))
  simp only [Pi.mul_apply,eval,norm_mul,Complex.norm_natCast,norm_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul u (pow_le_pow_left₀ (norm_nonneg _) v _)
    (by positivity) ((norm_nonneg _).trans u)) (Nat.cast_nonneg _)

variable [FiniteDimensional ℂ E]

theorem hol_moment (m : s ∈ D.locus q) (h : ∀ᶠ y in 𝓝 s, PotentialAt A q H y) (j : ℕ) :
    Hol (D.moment q H j) s := by
  let b := fun (i : A.ι (q s)) => A.localξ (q s) i ∘ q
  have u (i) : Hol (b i) s := (hol_localξ m.1 i).comp m.2
  have v (i) : Hol (fun y => H y (b i y)) s := by
    filter_upwards [h,(u i).near] with y l n
    exact (l (b i) n.cont (.of_forall fun _ => A.support_self _ _)).differentiableAt
  let f := fun (i : A.ι (q s)) (y : F) =>
    (A.m (q s) i : ℂ) * H y (b i y) * (b i y D.v)^j
  have r (i) : Hol (f i) s :=
    ((Hol.const _).mul (v i)).mul (((u i).apply (Hol.const _)).pow _)
  apply (Hol.sum (f := f) (s := Finset.univ) fun i _ => r i).congr
  filter_upwards [m.2.cont.eventually (bij_near m.1),m.2.cont.eventually (reduce m.1),
    m.2.cont.eventually (weight m.1)] with y t a g
  let e := Equiv.ofBijective _ t
  rw [← e.sum_comp (fun i => f i y)]
  unfold moment mixed sums
  exact Finset.sum_congr rfl fun i _ => by
    change f (A.classOf (q s) (q y) i) y = _
    simp only [f,b,Function.comp_apply,localξ,a,Pi.mul_apply,eval,g]

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
