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
public import LeanK6.SphereIntegrality.FamiliesOfForms.TraceDisc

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

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

def numerator (Z : D.Cylinder p) (t : E × ℂ) (z : ℂ) :=
  fit D.n (A.purePowers D.v (Z.q t)) (fun j => Z.extension j t) z

def values (Z : D.Cylinder p) : FieldValues (E × ℂ) E := fun t w =>
  Z.numerator t (w D.v) / D.det (Z.q t)

def regular (Z : D.Cylinder p) := Z.domain ∩ D.locus Z.q

theorem open_regular (Z : D.Cylinder p) : IsOpen Z.regular := Z.open_domain.inter (D.open_locus _)

theorem fit_eq {y : E × ℂ} (m : Z.q y ∈ D.good)
    (k : ∀ j, Z.extension j y = D.moment Z.q Z.H j y)
    {w : FormSpace E} (l : w ∈ A.support (Z.q y)) : Z.values y w = Z.H y w := by
  rw [values,numerator,funext k,moment_fit m Z.H l,mul_div_cancel_left₀ _ m.2]

variable [FiniteDimensional ℂ E]

theorem hol_values {y : E × ℂ} (m : y ∈ Z.regular) {w : E × ℂ → FormSpace E}
    (k : ContinuousAt w y) (l : ∀ᶠ z in 𝓝 y, w z ∈ A.support (Z.q z)) :
    Hol (fun z => Z.values z (w z)) y := by
  have e := m.2
  have d := (split e).hol k l
  have t (j) : Hol (fun x => A.purePowers D.v (Z.q x) j) y :=
    (hol_pure D.hol (D.mem e.1) _ j).comp e.2
  exact (hol_fit t (fun j => hol_extension m.1 j) (d.apply (Hol.const _)) _).div
    ((D.hol_det e.1.1).comp e.2) e.1.2

theorem extension_eq (h : x ∈ ball p Z.δ) (u : z ∈ ball 0 Z.radius) (n : Z.r ≤ ‖z‖) (j : ℕ) :
    Z.extension j (x,z) = D.moment Z.q Z.H j (x,z) := by
  let L := fun t : ℂ => p + t • (x-p)
  let f := fun t => Z.extension j (L t,z) - D.moment Z.q Z.H j (L t,z)
  have r : ‖z‖ ≤ 5*Z.r := by
    rw [mem_ball,dist_zero_right] at u
    linarith [Z.lt2,Z.rp]
  have a : L 0 = p := by simp [L]
  have b : L 1 = x := by simp [L]
  have k (t) (m : L t ∈ ball p Z.δ) : Hol f t := by
    have l := (Z.rim _ m z n r).1
    have g := ((hol_extension (Z := Z) (y := (L t,z)) ⟨m,u⟩ j).sub
      (hol_moment l.self_of_nhds.1 (l.mono fun _ g => g.2) j))
    exact g.comp_of_eq ((ray_hol p (x-p) t).prod (Hol.const z)) rfl
  have c : Convex ℝ (L ⁻¹' ball p Z.δ) := by
    intro i hi j hj r s hr hs w
    have l := convex_ball p Z.δ (show L i ∈ ball p Z.δ from hi)
      (show L j ∈ ball p Z.δ from hj) hr hs w
    rw [show r • L i + s • L j = L (r • i+s • j) by
      simp only [L,smul_add,add_smul,smul_assoc,add_add_add_comm]
      rw [← add_smul,w,one_smul]] at l
    exact l
  have d : L 0 ∈ ball p Z.δ := by rw [a]; exact Z.center
  have e : ∀ᶠ y in 𝓝 (0:ℂ), f y = 0 := by
    rcases (k 0 d).analytic.eventually_eq_zero_or_eventually_ne_zero with t|t
    · exact t
    obtain ⟨s,⟨R,g⟩,v⟩ := ((Z.routed_freq (x-p)).and_eventually t).exists
    exact (v (sub_eq_zero.mpr (g.extension_rim j u n))).elim
  have o := Hol.ident (f := f) c k d (show L 1 ∈ ball p Z.δ by rwa [b]) e
  simpa only [f,b,sub_eq_zero] using o

theorem rim_values {y : E × ℂ} (h : y ∈ Z.domain) (n : Z.r ≤ ‖y.2‖)
    {w : FormSpace E} (k : w ∈ A.support (Z.q y)) : Z.values y w = Z.H y w := by
  have l := mem_ball.mp h.2
  rw [dist_zero_right] at l
  exact fit_eq (Z.rim _ h.1 _ n (by linarith [Z.rp,Z.lt2])).1.self_of_nhds.1.1
    (extension_eq h.1 h.2 n) k

theorem rim_potential {y : E × ℂ} (h : y ∈ Z.domain) (n : Z.r < ‖y.2‖) :
    y ∈ Z.regular ∧ ∀ᶠ t in 𝓝 y, PotentialAt A Z.q Z.values t := by
  have l := mem_ball.mp h.2
  rw [dist_zero_right] at l
  have b : ∀ᶠ t in 𝓝 y, t ∈ Z.domain ∧ Z.r < ‖t.2‖ :=
    (Z.open_domain.eventually_mem h).and (continuous_snd.norm.continuousAt.eventually (lt_mem_nhds n))
  have d := (Z.rim _ h.1 _ n.le (by linarith [Z.lt2,Z.rp])).1
  refine ⟨⟨h,d.self_of_nhds.1⟩,?_⟩
  filter_upwards [d,b.eventually_nhds] with t m e
  exact m.2.congr (e.mono fun _ q _ w => rim_values q.1 q.2.le w)

theorem central_values (Z : D.Cylinder p) (u : z ∈ ball 0 Z.radius) (n : z ≠ 0) :
    (p,z) ∈ Z.regular ∧ Limited A Z.q Z.values (p,z) (Z.C * ‖z‖) := by
  have l := mem_ball.mp u
  rw [dist_zero_right] at l
  have v := (Z.axis z n (by linarith [Z.lt2,Z.rp])).self_of_nhds
  refine ⟨⟨⟨Z.center,u⟩,v.1.1⟩,fun w k => ?_⟩
  rw [fit_eq v.1.1.1 (fun j => Z.axis_eq j u n) k]
  exact v.2 _ k

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
