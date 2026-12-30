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

public import LeanK6.Rigidity.SphereActions.Bar

@[expose] public section

set_option autoImplicit false

/-! §4.1. The open spheres near a point of the moduli of stable spheres are
parametrized by the logarithms of the coordinates of a root chart and of the
total scale. A change of a logarithm by a period is a loop about a boundary
divisor, which is trivial in the twisted group. Therefore the labels in the
twisted group extend over a neighborhood of every point. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo

section Scaled
variable {m r : ℕ}

/-- All roots are multiplied by a nonzero number. -/
def Roots.scaled (u : Roots m r) {a : ℂ} (ha : a ≠ 0) : Roots m r where
  w i j := a * u.w i j
  symm i j := by rw [u.symm]
  diag i := by rw [u.diag,mul_zero]
  ne i j h := mul_ne_zero ha (u.ne i j h)
  add i k j hi hj := by rw [mul_pow,mul_pow,mul_pow,← mul_add,u.add i k j hi hj]

theorem Roots.scaled_stable (u : Roots m r) {a : ℂ} (ha : a ≠ 0) :
    (u.scaled ha).toStable = u.toStable :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun _ =>
    congrArg _ (mul_div_mul_left _ _ ha))

end Scaled

theorem Disc.nonempty {t₀ : ℂ} (d : Disc t₀) : d.S.Nonempty := by
  obtain ⟨t,ht,h0⟩ : ∃ t ∈ d.V, t ≠ 0 := by
    obtain ⟨t,h₁,h₂⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ d.openV ⟨_,d.center⟩
    exact ⟨t,h₁,h₂⟩
  obtain ⟨s,hs,-⟩ := d.log t ht h0
  exact ⟨s,hs⟩

variable {n r : ℕ} [NeZero r]

/-- Disks about the coordinates inside the domain of a root chart. -/
structure Box (c : Frame n r) (t₀ : Fin n → ℂ) where
  d : ∀ k, Disc (t₀ k)
  dom : ∀ t : Fin n → ℂ, (∀ k, t k ∈ (d k).V) → c.extend t ∈ c.domain

namespace Box
variable {c : Frame n r} {t₀ : Fin n → ℂ} (B : Box c t₀)

/-- The logarithms of the coordinates and of the scale. -/
def S : Set ((Fin n → ℂ) × ℂ) := {p | ∀ k, p.1 k ∈ (B.d k).S}

theorem S_open : IsOpen B.S := by
  have e : B.S = ⋂ k, {p | p.1 k ∈ (B.d k).S} := by
    ext p
    simp only [S,Set.mem_setOf_eq,Set.mem_iInter]
  rw [e]
  exact isOpen_iInter_of_finite fun k =>
    (B.d k).openS.preimage ((continuous_apply k).comp continuous_fst)

theorem S_convex : Convex ℝ B.S := fun _ hp _ hq _ _ ha hb hab k =>
  (B.d k).convex (hp k) (hq k) ha hb hab

theorem S_nonempty : B.S.Nonempty := by
  choose s hs using fun k => (B.d k).nonempty
  exact ⟨(s,0),hs⟩

instance : ContractibleSpace B.S := B.S_convex.contractibleSpace B.S_nonempty

instance : LocallyPathConnectedSpace B.S := B.S_open.locallyPathConnectedSpace

variable (c) in
/-- All coordinates, with the largest gap normalized to one. -/
def full (p : (Fin n → ℂ) × ℂ) : Fin (n+1) → ℂ := c.extend fun k => Complex.exp (p.1 k)

variable (c) in
theorem full_continuous : Continuous (full c) := by
  refine c.extend_contDiff.continuous.comp (continuous_pi fun k => ?_)
  exact Complex.continuous_exp.comp ((continuous_apply k).comp continuous_fst)

theorem full_domain {p : (Fin n → ℂ) × ℂ} (hp : p ∈ B.S) : full c p ∈ c.domain :=
  B.dom _ fun k => (B.d k).exp _ (hp k)

variable (c) in
theorem full_ne (p : (Fin n → ℂ) × ℂ) (a : Fin (n+1)) : full c p a ≠ 0 := by
  rcases Fin.eq_self_or_eq_succAbove c.peak a with rfl | ⟨b,rfl⟩
  · rw [full,c.extend_peak]
    exact one_ne_zero
  · rw [full,c.extend_apply]
    exact Complex.exp_ne_zero _

/-- The open sphere with given logarithms. -/
def root (p : B.S) : Roots (n+2) r :=
  (Frame.roots (B.full_domain p.property) (full_ne c p.val)).scaled (Complex.exp_ne_zero p.val.2)

theorem root_w (p : B.S) {i j : Fin (n+2)} (h : i < j) : (B.root p).w i j =
    Complex.exp p.val.2 * c.size 0 (Fin.last (n+1)) i j (full c p.val) := by
  change _ * (Frame.roots _ _).w i j = _
  rw [Frame.roots_w _ _ h]
  rfl

theorem root_continuous : Continuous B.root := by
  have key (i j : Fin (n+2)) (h : i < j) : Continuous fun p => (B.root p).w i j := by
    simp only [B.root_w _ h]
    refine continuous_iff_continuousAt.mpr fun p => ContinuousAt.mul ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_snd.comp continuous_subtypeVal)).continuousAt
    · exact ContinuousAt.comp (f := fun p : B.S => full c p.val)
        (Frame.size_continuousAt (B.full_domain p.property) _ _ h)
        ((full_continuous c).comp continuous_subtypeVal).continuousAt
  refine Roots.continuous_of fun i j => ?_
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · subst h
    simp only [Roots.diag]
    exact continuous_const
  · simp only [Roots.symm _ i j]
    exact key j i h

/-- The spheres with coordinates in the disks. -/
def V : Set (Stable (n+2) r) :=
  {v | v ∈ c.region ∧ ∀ k, c.coord v.val (c.peak.succAbove k) ∈ (B.d k).V}

theorem V_open : IsOpen B.V := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨h₁,h₂⟩
  have ev : ∀ᶠ w : Stable (n+2) r in 𝓝 v, ∀ k,
      c.coord w.val (c.peak.succAbove k) ∈ (B.d k).V :=
    eventually_all.mpr fun k => (continuousAt_pi.mp (Frame.coord_continuousAt h₁) _).eventually
      ((B.d k).openV.mem_nhds (h₂ k))
  filter_upwards [c.region_open.mem_nhds h₁,ev] with w a b
  exact ⟨a,b⟩

theorem root_sphere (p : B.S) : (B.root p).toStable =
    c.sphere (B.root p).toStable (full c p.val) := by
  rw [Frame.sphere_roots _ (B.full_domain p.property) (full_ne c p.val)]
  exact Roots.scaled_stable _ _

theorem root_region (p : B.S) : (B.root p).toStable ∈ c.region := by
  rw [root_sphere]
  exact Frame.sphere_region _ (B.full_domain p.property)

theorem root_coord (p : B.S) (k : Fin n) :
    c.coord (B.root p).toStable.val (c.peak.succAbove k) = Complex.exp (p.val.1 k) := by
  rw [root_sphere,Frame.coord_sphere _ (B.full_domain p.property) (Fin.succAbove_ne _ _),full,
    c.extend_apply]

theorem root_mem (p : B.S) : (B.root p).toStable ∈ B.V :=
  ⟨B.root_region p,fun k => by
    rw [root_coord]
    exact (B.d k).exp _ (p.property k)⟩

theorem root_peak (p : B.S) :
    (B.root p).w c.peak.castSucc c.peak.succ = Complex.exp p.val.2 := by
  have e : top c.order c.peak.castSucc c.peak.succ = c.peak := by
    refine top_eq Fin.castSucc_lt_succ c.inj (mem_gaps.mpr ⟨le_rfl,Nat.lt_succ_self _⟩) ?_
    intro l hl
    rw [mem_gaps,Fin.val_castSucc,Fin.val_succ] at hl
    rw [show l = c.peak from Fin.ext (by omega)]
  rw [B.root_w p Fin.castSucc_lt_succ,Frame.size,Frame.branch_gap (B.full_domain p.property),e]
  change _ * (climb c.order _ c.peak c.peak * 1) = _
  rw [climb_self,mul_one,mul_one]

/-- An open sphere is determined by its coordinates and its scale. -/
theorem root_eq {u : Roots (n+2) r} (hu : u.toStable ∈ B.V) (p : B.S)
    (h₁ : ∀ k, Complex.exp (p.val.1 k) = c.coord u.toStable.val (c.peak.succAbove k))
    (h₂ : Complex.exp p.val.2 = u.w c.peak.castSucc c.peak.succ) : B.root p = u := by
  have e : full c p.val = c.coord u.ratio := by
    rw [full,funext h₁]
    exact c.extend_coord _
  have key (i j : Fin (n+2)) (h : i < j) : (B.root p).w i j = u.w i j := by
    rw [B.root_w p h,e,Frame.size_coord hu.1 (Fin.zero_le _) h (Fin.le_last _),h₂]
    exact mul_div_cancel₀ _ (u.ne _ _ Fin.castSucc_lt_succ.ne)
  refine Roots.ext fun i j => ?_
  rcases lt_trichotomy i j with h | h | h
  · exact key i j h
  · rw [h,Roots.diag,Roots.diag]
  · rw [Roots.symm,key j i h,Roots.symm]

theorem coord_ne (u : Roots (n+2) r) (k : Fin n) :
    c.coord u.toStable.val (c.peak.succAbove k) ≠ 0 := by
  change c.coord u.ratio _ ≠ 0
  rw [c.coord_ratio u (Fin.succAbove_ne _ _)]
  exact div_ne_zero (u.ne _ _ Fin.castSucc_lt_succ.ne) (u.ne _ _ Fin.castSucc_lt_succ.ne)

theorem exists_root {u : Roots (n+2) r} (hu : u.toStable ∈ B.V) : ∃ p : B.S, B.root p = u := by
  choose s hs e using fun k => (B.d k).log _ (hu.2 k) (coord_ne u k)
  exact ⟨⟨(s,Complex.log (u.w c.peak.castSucc c.peak.succ)),hs⟩,
    B.root_eq hu _ e (Complex.exp_log (u.ne _ _ Fin.castSucc_lt_succ.ne))⟩

theorem range_root : Set.range B.root = Roots.toStable ⁻¹' B.V := by
  ext u
  constructor
  · rintro ⟨p,rfl⟩
    exact B.root_mem p
  · exact B.exists_root

theorem open_connected : IsPathConnected (Roots.toStable (m := n+2) (r := r) ⁻¹' B.V) := by
  rw [← range_root]
  exact isPathConnected_range B.root_continuous

end Box
end LeanK6.PeriodMaps.Spheres
end
