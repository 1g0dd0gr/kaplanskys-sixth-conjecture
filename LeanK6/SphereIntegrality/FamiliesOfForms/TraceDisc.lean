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
public import LeanK6.SphereIntegrality.FamiliesOfForms.BranchMoment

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

def radius (Z : D.Cylinder p) := 3 * Z.r / 2
theorem lt (Z : D.Cylinder p) : Z.r < Z.radius := by unfold radius; linarith [Z.rp]
theorem rpos (Z : D.Cylinder p) : 0 < Z.radius := Z.rp.trans Z.lt
theorem lt2 (Z : D.Cylinder p) : Z.radius < 2*Z.r := by unfold radius; linarith [Z.rp]

def extension (Z : D.Cylinder p) (j : ℕ) (y : E × ℂ) :=
  CInt 0 Z.radius (fun w => (w-y.2)⁻¹ * D.moment Z.q Z.H j (y.1,w))

def domain (Z : D.Cylinder p) := ball p Z.δ ×ˢ ball (0:ℂ) Z.radius

theorem open_domain (Z : D.Cylinder p) : IsOpen Z.domain := isOpen_ball.prod isOpen_ball
theorem convex_domain (Z : D.Cylinder p) : Convex ℝ Z.domain := (convex_ball _ _).prod (convex_ball _ _)
theorem domain_center (Z : D.Cylinder p) : (p,0) ∈ Z.domain := ⟨Z.center,mem_ball_self Z.rpos⟩
theorem inside_domain {y : E × ℂ} (a : y ∈ Z.domain) :
    Z.q y ∈ D.U ∧ Tight A Z.q Z.M y := by
  have b := mem_ball.mp a.2
  rw [dist_zero_right] at b
  exact Z.inside _ a.1 _ (by linarith [Z.lt2,Z.rp])

theorem off (h : x ∈ ball p Z.δ) (u : ‖z‖ < 2*Z.r) (n : z ∉ Z.obstacles x) :
    z ∈ D.locus (Z.q ∘ central x) :=
  ⟨((at_iff h (show ‖z‖ ≤ 5*Z.r by linarith [Z.rp])).mpr n).1,
    (shift_hol Z.v _).comp (central_hol _ _)⟩

theorem ring_good (h : x ∈ ball p Z.δ) (l : Z.r ≤ ‖z‖) :
    z ∉ Z.obstacles x := fun t => not_lt_of_ge l (small h t)

theorem avoid_finite (s : Finset ℂ) (z : ℂ) : ∀ᶠ t in 𝓝[≠] z, t ∉ s := by
  have o : z ∈ (↑(s.erase z) : Set ℂ)ᶜ := Finset.notMem_erase _ _
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((s.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds o),self_mem_nhdsWithin] with t d e
  exact fun n => d (Finset.mem_erase.mpr ⟨e,n⟩)

variable [FiniteDimensional ℂ E]
variable {H : FieldValues ℂ E} {L : ℝ}

theorem hol_extension {y : E × ℂ} (a : y ∈ Z.domain) (j : ℕ) : Hol (Z.extension j) y := by
  let f := fun t : (E × ℂ) × ℂ => (t.2-t.1.2)⁻¹ * D.moment Z.q Z.H j (t.1.1,t.2)
  apply CInt_hol (L := f) Z.rpos.le
  intro w b
  have n : w ≠ y.2 := by
    rintro rfl
    exact (mem_ball.mp a.2).ne (mem_sphere.mp b)
  rw [mem_sphere,dist_zero_right] at b
  have d := (Z.rim y.1 a.1 w (by linarith [Z.lt]) (by linarith [Z.lt2,Z.rp])).1
  have k := hol_moment d.self_of_nhds.1 (d.mono fun _ l => l.2) j
  exact ((Hol.snd.sub (Hol.snd.comp Hol.fst)).inv (sub_ne_zero.mpr n)).mul
    (k.comp_of_eq ((Hol.fst.comp Hol.fst).prod Hol.snd) rfl)

theorem slice_hol (h : x ∈ ball p Z.δ)
    (t : ∀ z : ℂ, ‖z‖ < 2*Z.r → z ≠ 0 → z ∉ Z.obstacles x → PotentialAt A (Z.q ∘ central x) H z)
    (j : ℕ) (u : ‖z‖ < 2*Z.r) (n : z ∉ Z.obstacles x) (nz : z ≠ 0) :
    Hol (D.moment (Z.q ∘ central x) H j) z := by
  apply hol_moment (off h u n)
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds u),
    (Z.obstacles x).finite_toSet.isClosed.isOpen_compl.eventually_mem n,eventually_ne_nhds nz] with w l v o using t w l o v

theorem slice_fill (h : x ∈ ball p Z.δ)
    (t : ∀ z : ℂ, ‖z‖ < 2*Z.r → z ≠ 0 → z ∉ Z.obstacles x → PotentialAt A (Z.q ∘ central x) H z)
    (k : ∀ z : ℂ, ‖z‖ < 2*Z.r → z ≠ 0 → z ∉ Z.obstacles x → Limited A (Z.q ∘ central x) H z L)
    (j : ℕ) {z : ℂ} (u : ‖z‖ < 2*Z.r) :
    Hol (fill (D.moment (Z.q ∘ central x) H j)) z := by
  have b : ∀ᶠ y in 𝓝[≠] z, ‖y‖ < 2*Z.r ∧ y ∉ Z.obstacles x ∧ y ≠ 0 :=
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds u)).filter_mono
      nhdsWithin_le_nhds).and ((avoid_finite _ _).and ((avoid_finite {0} z).mono fun _ e =>
        fun m => e (Finset.mem_singleton.mpr m)))
  have m := (Z.inside x h z (by linarith [Z.rp])).1
  obtain ⟨K,_,d⟩ := bounded (D.sub m)
  have o : Hol (Z.q ∘ central x) z := (shift_hol _ _).comp (central_hol _ _)
  have a : ∀ᶠ y in 𝓝[≠] z, ‖D.moment (Z.q ∘ central x) H j y‖ ≤
      (A.rank:ℝ) * (L * (K * ‖D.v‖)^j) := by
    filter_upwards [b,(o.cont.tendsto.mono_left nhdsWithin_le_nhds).eventually d] with y l v
    exact D.moment_bound v (k y l.1 l.2.2 l.2.1) j
  obtain ⟨g,p,q⟩ := ComplexAnalysis.remove (b.mono fun y r => slice_hol h t j r.1 r.2.1 r.2.2) ⟨_,a⟩
  exact fill_hol p q.symm


theorem slice_eq (h : x ∈ ball p Z.δ)
    (t : ∀ z : ℂ, ‖z‖ < 2*Z.r → z ≠ 0 → z ∉ Z.obstacles x → PotentialAt A (Z.q ∘ central x) H z)
    (k : ∀ z : ℂ, ‖z‖ < 2*Z.r → z ≠ 0 → z ∉ Z.obstacles x → Limited A (Z.q ∘ central x) H z L)
    (r : ∀ z : ℂ, ‖z‖ = Z.radius → ∀ w ∈ A.support (Z.q (x,z)), H z w = Z.H (x,z) w)
    (j : ℕ) (u : z ∈ ball 0 Z.radius) (n : z ∉ Z.obstacles x) (nz : z ≠ 0) :
    Z.extension j (x,z) = D.moment (Z.q ∘ central x) H j z := by
  let f := D.moment (Z.q ∘ central x) H j
  have m (y) (b : y ∈ closedBall (0:ℂ) Z.radius) : ‖y‖ < 2*Z.r :=
    (by simpa [mem_closedBall] using b : ‖y‖ ≤ Z.radius).trans_lt Z.lt2
  have d : ∀ y ∈ closedBall (0:ℂ) Z.radius, Hol (fill f) y :=
    fun _ l => slice_fill h t k j (m _ l)
  have l := fill_eq (slice_hol h t j (m _ (ball_subset_closedBall u)) n nz).cont
  refine Eq.trans ?_ ((CInt_value d u).trans l)
  apply CInt_congr Z.rpos.le
  intro y b
  have a := m y (sphere_subset_closedBall b)
  rw [mem_sphere,dist_zero_right] at b
  have p := slice_hol h t j a (ring_good h (by linarith [Z.lt]))
    (norm_pos_iff.mp (b.symm ▸ Z.rpos))
  unfold f
  dsimp only
  rw [fill_eq p.cont]
  exact congrArg ((y-z)⁻¹ * ·)
    (D.moment_congr (s := y) (q := Z.q ∘ central x) (H := Z.H ∘ central x)
      (J := H) (fun _ u => (r y b _ u).symm) j)

theorem Routed.extension_rim (k : Z.Routed R x) (j : ℕ)
    (u : z ∈ ball 0 Z.radius) (n : Z.r ≤ ‖z‖) :
    Z.extension j (x,z) = D.moment Z.q Z.H j (x,z) := by
  have e := slice_eq k.inside (H := Z.patch R x) (L := _) (fun _ a _ => k.potential a) (fun _ a _ => k.limit a)
    (fun _ a => fun _ b => k.patch_rim (by linarith [Z.lt]) (by linarith [Z.lt2]) b) j u
      (ring_good k.inside n) (norm_pos_iff.mp (Z.rp.trans_le n))
  refine e.trans (D.moment_congr (s := z) (q := Z.q ∘ central x)
    (H := Z.patch R x) (J := Z.H ∘ central x) ?_ j)
  intro w m
  rw [mem_ball,dist_zero_right] at u
  exact k.patch_rim n (u.trans Z.lt2) m


theorem axis_eq (Z : D.Cylinder p) (j : ℕ) (u : z ∈ ball 0 Z.radius) (n : z ≠ 0) :
    Z.extension j (p,z) = D.moment Z.q Z.H j (p,z) := by
  have s (w : ℂ) (u : ‖w‖ < 2*Z.r) (a : w ≠ 0) :
      D.Aligned Z.q Z.H (p,w) ∧ Limited A Z.q Z.H (p,w) (Z.C*(5*Z.r)) := by
    have d : ‖w‖ ≤ 5*Z.r := by linarith [Z.rp]
    have b := (Z.axis w a d).self_of_nhds
    exact ⟨b.1,fun f m => (b.2 _ m).trans (mul_le_mul_of_nonneg_left d Z.cp.le)⟩
  exact slice_eq Z.center (H := Z.H ∘ central p) (L := Z.C*(5*Z.r))
    (fun w k m _ => pull_value (s w k m).1.1 (central_hol _ _) (s w k m).1.2)
    (fun w k m _ => (s w k m).2) (fun _ _ _ _ => rfl) j u (fun v =>
      n (Z.centered _ ((obstacle Z.center).mp v).1 ((obstacle Z.center).mp v).2)) n

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
