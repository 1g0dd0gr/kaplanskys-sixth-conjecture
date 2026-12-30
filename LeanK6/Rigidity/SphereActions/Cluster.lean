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

public import LeanK6.Rigidity.SphereActions.Spin

@[expose] public section

set_option autoImplicit false

/-! §4.1. The full turn of any disk is conjugate to the full twist about a
disk of consecutive strands: shrink the disk and move it off the vertical
lines through the other marks. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter Set
open LeanK6.ColoredSpheres.Braid.DiskBraids
open LeanK6.PeriodMaps.Sphere.Geo
open scoped Classical

namespace Step
variable {B G G' : Type*} [TopologicalSpace B] [Group G] [Group G'] (τ : Step B G)

/-- The image of a transport under a homomorphism. -/
def map (φ : G →* G') : Step B G' where
  val x y := φ (τ.val x y)
  germ b := by
    filter_upwards [τ.germ b] with x hx
    filter_upwards [hx] with y hy
    rw [hy,map_mul]

variable {τ}

theorem Flat.map {S : Type*} [TopologicalSpace S] {H : S → B} {f : S → G} (h : τ.Flat H f)
    (φ : G →* G') : (τ.map φ).Flat H (φ ∘ f) := fun s => by
  filter_upwards [h s] with t ht
  change φ (f t) = φ (f s) * φ _
  rw [ht,map_mul]

theorem Flat.period {H : ℝ → B} {f : ℝ → G} (hf : τ.Flat H f) {p : ℝ}
    (hp : ∀ θ, H (θ+p) = H θ) (n : ℕ) : (f 0)⁻¹ * f (n*p) = ((f 0)⁻¹ * f p) ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,inv_mul_cancel,pow_zero]
  | succ n ih =>
    have shift : ∀ n : ℕ, ∀ θ, H (θ+n*p) = H θ := by
      intro n
      induction n with
      | zero => intro θ; rw [Nat.cast_zero,zero_mul,add_zero]
      | succ n ih => intro θ; rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,hp,ih]
    have g : τ.Flat H (fun θ => f (θ+n*p)) := by
      have h := hf.comp (k := fun θ : ℝ => θ+n*p) (by fun_prop)
      rwa [show H ∘ (fun θ : ℝ => θ+n*p) = H from funext (shift n)] at h
    have t := g.transport hf 0 p
    rw [zero_add] at t
    rw [pow_succ,← ih,← t,Nat.cast_succ,add_mul,one_mul,add_comm p]
    group

end Step

variable {m : ℕ}

/-- Convex sets of positions are blocks. -/
theorem exists_block (P : Set (Fin m)) (conv : ∀ a ∈ P, ∀ b ∈ P, ∀ p, a ≤ p → p ≤ b → p ∈ P) :
    ∃ l t, l+t ≤ m ∧ ∀ k : Fin m, k ∈ P ↔ l ≤ k.val ∧ k.val < l+t := by
  by_cases h : P.Nonempty
  · have ne : P.toFinset.Nonempty := Set.toFinset_nonempty.mpr h
    let a := P.toFinset.min' ne
    let b := P.toFinset.max' ne
    have ha : a ∈ P := Set.mem_toFinset.mp (P.toFinset.min'_mem ne)
    have hb : b ∈ P := Set.mem_toFinset.mp (P.toFinset.max'_mem ne)
    have ab : a.val ≤ b.val := P.toFinset.min'_le b (Set.mem_toFinset.mpr hb)
    refine ⟨a.val,b.val+1-a.val,by have := b.isLt; omega,fun k => ⟨fun hk => ?_,fun hk => ?_⟩⟩
    · have h₁ : a.val ≤ k.val := P.toFinset.min'_le k (Set.mem_toFinset.mpr hk)
      have h₂ : k.val ≤ b.val := P.toFinset.le_max' k (Set.mem_toFinset.mpr hk)
      omega
    · exact conv a ha b hb k (Fin.le_def.mpr hk.1) (Fin.le_def.mpr (by omega))
  · refine ⟨0,0,Nat.zero_le _,fun k => ⟨fun hk => absurd ⟨k,hk⟩ h,fun hk => by omega⟩⟩

theorem front_strip {z : Conf m} {c : ℂ} {i j : Fin m} (h : ‖z.val i - c‖ < |(z.val j - c).re|) :
    Front (z.val j - z.val i) ↔ 0 < (z.val j - c).re := by
  have b := abs_le.mp (Complex.abs_re_le_norm (z.val i - c))
  have e : (z.val j - z.val i).re = (z.val j - c).re - (z.val i - c).re := by
    rw [← Complex.sub_re,sub_sub_sub_cancel_right]
  unfold Front
  rw [e]
  rcases le_or_gt (z.val j - c).re 0 with n | n
  · rw [abs_of_nonpos n] at h
    constructor
    · rintro (k | ⟨k,-⟩) <;> linarith
    · intro k; linarith
  · rw [abs_of_pos n] at h
    exact ⟨fun _ => n,fun _ => Or.inl (by linarith)⟩

theorem exists_strip {z : Conf m} {c : ℂ} {I : Set (Fin m)}
    (h : ∀ i ∈ I, ∀ j ∉ I, ‖z.val i - c‖ < |(z.val j - c).re|) : ∃ l t, Strip z c I l t := by
  obtain ⟨l,t,hb,hk⟩ := exists_block {p | rank z p ∈ I} (by
    intro a ha b hb p h₁ h₂
    by_contra hp
    have ha' : rank z a ∈ I := ha
    have hb' : rank z b ∈ I := hb
    have hp' : rank z p ∉ I := hp
    have n₁ : a ≠ p := fun e => hp (e ▸ ha)
    have n₂ : p ≠ b := fun e => hp (e ▸ hb)
    have f₁ : Front (z.val (rank z p) - z.val (rank z a)) := by
      rw [← rank_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact lt_of_le_of_ne h₁ n₁
    have f₂ : Front (z.val (rank z b) - z.val (rank z p)) := by
      rw [← rank_front,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact lt_of_le_of_ne h₂ n₂
    have g₁ := (front_strip (h _ ha' _ hp')).mp f₁
    have g₂ := mt (front_strip (h _ hb' _ hp')).mpr (by
      rw [front_not (sub_ne_zero.mpr fun e => n₂ ((rank z).injective (z.property e))),neg_sub]
      exact f₂)
    exact g₂ g₁)
  refine ⟨l,t,hb,fun k => ?_,h⟩
  have := hk ((rank z).symm k)
  rwa [Set.mem_setOf_eq,Equiv.apply_symm_apply] at this

/-- The clamp of a real number to the unit interval. -/
def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp_continuous : Continuous clamp := by unfold clamp; fun_prop
theorem clamp_zero : clamp 0 = 0 := by simp [clamp]
theorem clamp_one : clamp 1 = 1 := by simp [clamp]
theorem clamp_nonneg (u : ℝ) : 0 ≤ clamp u := le_max_left _ _
theorem clamp_le (u : ℝ) : clamp u ≤ 1 := max_le zero_le_one (min_le_left _ _)

section Shrink
variable (z : Conf m) (c : ℂ) (I : Set (Fin m)) (δ ε : ℝ)

/-- The disk of the marks of I shrinks, moves and turns. -/
def shrinkVal (u θ : ℝ) (k : Fin m) : ℂ :=
  if k ∈ I then c + ((clamp u * δ : ℝ) : ℂ) +
    ((1 - clamp u + clamp u * ε : ℝ) : ℂ) * spinBy θ (z.val k - c) else z.val k

variable {z c I δ ε}

theorem shrink_injective (h₀ : 0 < ε) (h₁ : ε ≤ 1)
    (hδ : ∀ i ∈ I, ∀ j ∉ I, ‖z.val i - c‖ + |δ| < ‖z.val j - c‖) (u θ : ℝ) :
    Function.Injective (shrinkVal z c I δ ε u θ) := by
  have p₀ := clamp_nonneg u
  have p₁ := clamp_le u
  have pos : 0 < 1 - clamp u + clamp u * ε := by
    rcases p₁.eq_or_lt with e | e
    · rw [e]; linarith
    · have := mul_nonneg p₀ h₀.le
      linarith
  have le : 1 - clamp u + clamp u * ε ≤ 1 := by nlinarith
  have mixed {i j : Fin m} (hi : i ∈ I) (hj : j ∉ I) :
      c + ((clamp u * δ : ℝ) : ℂ) + ((1 - clamp u + clamp u * ε : ℝ) : ℂ) *
        spinBy θ (z.val i - c) ≠ z.val j := by
    intro e
    have b : ‖z.val j - c‖ ≤ ‖z.val i - c‖ + |δ| := by
      have n₁ : ‖((clamp u * δ : ℝ) : ℂ)‖ ≤ |δ| := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg p₀]
        exact mul_le_of_le_one_left (abs_nonneg _) p₁
      have n₂ : ‖((1 - clamp u + clamp u * ε : ℝ) : ℂ) * spinBy θ (z.val i - c)‖ ≤
          ‖z.val i - c‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,norm_spinBy]
        exact mul_le_of_le_one_left (norm_nonneg _) le
      rw [← e,add_assoc,add_sub_cancel_left,add_comm ‖z.val i - c‖]
      exact (norm_add_le _ _).trans (add_le_add n₁ n₂)
    exact absurd (hδ i hi j hj) (not_lt.mpr b)
  intro i j e
  unfold shrinkVal at e
  split_ifs at e with hi hj hj
  · have e' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne') (add_left_cancel e)
    exact z.property (sub_left_injective (spinBy_injective θ e'))
  · exact absurd e (mixed hi hj)
  · exact absurd e.symm (mixed hj hi)
  · exact z.property e

end Shrink

/-- The full turn of a disk is conjugate to a full twist. -/
theorem isolated_turn {z : Conf m} {c : ℂ} {I : Set (Fin m)} (h : Isolated z c I) {f : ℝ → Disk m}
    (hf : (crossing m).Flat (spin z h) f) :
    ∃ (b : Disk m) (l t : ℕ), l+t ≤ m ∧ (f 0)⁻¹ * f (2*Real.pi) = b * twist m l t * b⁻¹ := by
  obtain ⟨g,hg,gap⟩ : ∃ g : ℝ, 0 < g ∧ ∀ i ∈ I, ∀ j ∉ I, ‖z.val i - c‖ + g ≤ ‖z.val j - c‖ := by
    have ev : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ i j, i ∈ I → j ∉ I → ‖z.val i - c‖ + g ≤ ‖z.val j - c‖ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hi : i ∈ I
      · by_cases hj : j ∈ I
        · exact Eventually.of_forall fun _ _ q => absurd hj q
        · have := h i hi j hj
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr this))] with g hg _ _
          have hg' : g < ‖z.val j - c‖ - ‖z.val i - c‖ := hg
          linarith
      · exact Eventually.of_forall fun _ q => absurd q hi
    obtain ⟨g,h₁,h₂⟩ := (ev.and self_mem_nhdsWithin).exists
    exact ⟨g,h₂,fun i hi j hj => h₁ i j hi hj⟩
  obtain ⟨δ,hδ,off⟩ : ∃ δ : ℝ, |δ| < g ∧ ∀ j, (z.val j - c).re ≠ δ := by
    have inf : (Ioo 0 g).Infinite := Ioo_infinite hg
    obtain ⟨δ,h₁,h₂⟩ := (inf.sdiff (Set.finite_range fun j => (z.val j - c).re)).nonempty
    exact ⟨δ,by rw [abs_of_pos h₁.1]; exact h₁.2,fun j e => h₂ ⟨j,e⟩⟩
  obtain ⟨ε,h₀,h₁,small⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i j, ε * ‖z.val i - c‖ < |(z.val j - c).re - δ| := by
    have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, ε * ‖z.val i - c‖ < |(z.val j - c).re - δ| := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => nhdsWithin_le_nhds ?_
      have t : Tendsto (fun ε : ℝ => ε * ‖z.val i - c‖) (𝓝 0) (𝓝 (0 * ‖z.val i - c‖)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at t
      exact t.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (off j))))
    have ev₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    obtain ⟨ε,⟨a,b⟩,c⟩ := ((ev.and ev₁).and self_mem_nhdsWithin).exists
    exact ⟨ε,c,b,a⟩
  let G (p : ℝ × ℝ) : Conf m := ⟨shrinkVal z c I δ ε p.1 p.2,
    shrink_injective h₀ h₁ (fun i hi j hj => by linarith [gap i hi j hj]) p.1 p.2⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    unfold shrinkVal
    by_cases hk : k ∈ I
    · simp only [ite_eq_left hk]
      have h₁ : Continuous fun p : ℝ × ℝ => clamp p.1 := clamp_continuous.comp continuous_fst
      have h₂ : Continuous fun p : ℝ × ℝ => spinBy p.2 (z.val k - c) :=
        (spinBy_continuous _).comp continuous_snd
      fun_prop
    · simp only [ite_eq_right hk]
      exact continuous_const
  obtain ⟨F,hF,-⟩ := Step.exists_flat (τ := crossing m) hG (0,0) 1
  -- the start of the family
  have start (θ : ℝ) : G (0,θ) = spin z h θ := by
    apply Subtype.ext
    funext k
    change shrinkVal z c I δ ε 0 θ k = _
    unfold shrinkVal
    by_cases hk : k ∈ I
    · rw [spin_in h θ hk,ite_eq_left hk,clamp_zero]
      push_cast
      ring
    · rw [spin_out h θ hk,ite_eq_right hk]
  have a₁ : (F (0,0))⁻¹ * F (0,2*Real.pi) = (f 0)⁻¹ * f (2*Real.pi) := by
    have h₁ := hF.comp (k := fun θ : ℝ => ((0 : ℝ),θ)) (by fun_prop)
    rw [show G ∘ (fun θ : ℝ => ((0 : ℝ),θ)) = spin z h from funext start] at h₁
    exact h₁.transport hf 0 (2*Real.pi)
  -- the end of the family lies in a strip
  let z' := G (1,0)
  have val' (k : Fin m) : z'.val k =
      if k ∈ I then c + (δ : ℂ) + (ε : ℂ) * (z.val k - c) else z.val k := by
    change shrinkVal z c I δ ε 1 0 k = _
    unfold shrinkVal
    rw [clamp_one,spinBy_zero]
    push_cast
    congr 1
    ring
  have strip : ∀ i ∈ I, ∀ j ∉ I, ‖z'.val i - (c+δ)‖ < |(z'.val j - (c+δ)).re| := by
    intro i hi j hj
    rw [val',val',ite_eq_left hi,ite_eq_right hj,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg h₀.le,← sub_sub,Complex.sub_re _ (δ : ℂ),Complex.ofReal_re]
    exact small i j
  obtain ⟨l,t,s⟩ := exists_strip strip
  have stop (θ : ℝ) : G (1,θ) = spin z' s.isolated θ := by
    apply Subtype.ext
    funext k
    by_cases hk : k ∈ I
    · rw [spin_in _ _ hk,val',ite_eq_left hk,add_sub_cancel_left]
      change shrinkVal z c I δ ε 1 θ k = _
      unfold shrinkVal
      rw [ite_eq_left hk,clamp_one,spinBy,spinBy]
      push_cast
      ring
    · rw [spin_out _ _ hk,val',ite_eq_right hk]
      change shrinkVal z c I δ ε 1 θ k = _
      unfold shrinkVal
      rw [ite_eq_right hk]
  have a₂ : (F (1,0))⁻¹ * F (1,2*Real.pi) = twist m l t := by
    have h₁ := hF.comp (k := fun θ : ℝ => ((1 : ℝ),θ)) (by fun_prop)
    rw [show G ∘ (fun θ : ℝ => ((1 : ℝ),θ)) = spin z' s.isolated from funext stop] at h₁
    exact s.full_turn h₁
  have a₃ : (F (0,0))⁻¹ * F (1,0) = (F (0,2*Real.pi))⁻¹ * F (1,2*Real.pi) := by
    have h₁ := hF.comp (k := fun u : ℝ => (u,(0 : ℝ))) (by fun_prop)
    have h₂ := hF.comp (k := fun u : ℝ => (u,2*Real.pi)) (by fun_prop)
    have e : G ∘ (fun u : ℝ => (u,2*Real.pi)) = G ∘ (fun u : ℝ => (u,(0 : ℝ))) := by
      funext u
      apply Subtype.ext
      funext k
      change shrinkVal z c I δ ε u (2*Real.pi) k = shrinkVal z c I δ ε u 0 k
      unfold shrinkVal
      rw [two_mul,spinBy_add,spinBy_pi,spinBy_pi,neg_neg,spinBy_zero]
    rw [e] at h₂
    exact h₁.transport h₂ 0 1
  refine ⟨(F (0,0))⁻¹ * F (1,0),l,t,s.bound,?_⟩
  rw [← a₁,← a₂]
  nth_rw 2 [a₃]
  group

end LeanK6.PeriodMaps.Spheres
end
