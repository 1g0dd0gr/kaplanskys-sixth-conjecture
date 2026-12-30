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

public import LeanK6.Rigidity.HarmonicForms.Drift

@[expose] public section

set_option autoImplicit false

/-! §4.1. Every cocycle with values in a representation with a harmonic
metric has a primitive which satisfies the harmonic equation. The equation
is solved with a small constant, and the constant tends to zero: if the
solutions were not bounded, their directions would converge to an invariant
vector, which contradicts the vanishing of the integral of a divergence. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Lift
variable {Γ : Type} [Group Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The affine action of a cocycle, as a linear action on a larger space. -/
def lifted (ρ : Γ →* (V →L[ℝ] V)) (z : Γ → V) (hz : ∀ g h, z (g*h) = ρ g (z h)+z g) :
    Γ →* ((V × ℝ) →L[ℝ] (V × ℝ)) where
  toFun g := ((ρ g).comp (ContinuousLinearMap.fst ℝ V ℝ)+
    (ContinuousLinearMap.toSpanSingleton ℝ (z g)).comp (ContinuousLinearMap.snd ℝ V ℝ)).prod
      (ContinuousLinearMap.snd ℝ V ℝ)
  map_one' := by
    have z1 : z 1 = 0 := by
      have h := hz 1 1
      rw [mul_one,map_one] at h
      exact left_eq_add.mp h
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    change ρ 1 x.1+x.2 • z 1 = x.1
    rw [z1,smul_zero,add_zero,map_one]; rfl
  map_mul' g h := ContinuousLinearMap.ext fun x => Prod.ext (by
    change ρ (g*h) x.1+x.2 • z (g*h) = ρ g (ρ h x.1+x.2 • z h)+x.2 • z g
    rw [hz,map_mul,map_add,map_smul,smul_add,add_assoc]; rfl) rfl

theorem lifted_apply (ρ : Γ →* (V →L[ℝ] V)) (z : Γ → V) (hz : ∀ g h, z (g*h) = ρ g (z h)+z g)
    (g : Γ) (x : V × ℝ) : lifted ρ z hz g x = (ρ g x.1+x.2 • z g,x.2) := rfl
end Lift

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W}
  {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {σ : Γ →* (V →L[ℝ] V)} {σ' : Γ →* (V' →L[ℝ] V')}

/-- Averages are compatible with equivariant linear maps. -/
theorem av_map (T : V →L[ℝ] V') (hT : ∀ g v, T (σ g v) = σ' g (T v)) (i : N.ι) (h : W → V) (p : X) :
    T (N.av σ i h p) = N.av σ' i (fun x => T (h x)) p := by
  have m : T (∑ᶠ g : Γ, σ g (N.ext i h (g⁻¹ • p))) = ∑ᶠ g : Γ, T (σ g (N.ext i h (g⁻¹ • p))) :=
    (T.toLinearMap.toAddMonoidHom).map_finsum (av_support i h p)
  rw [av,av,m]
  refine finsum_congr fun g => ?_
  rw [hT]
  congr 1
  by_cases ex : ∃ x ∈ ball (0 : W) 4, N.c i x = g⁻¹ • p
  · obtain ⟨x,hx,ex⟩ := ex
    rw [← ex,ext_at i _ hx,ext_at i _ hx,Rotations.total,Rotations.total,map_sum]
  · push Not at ex
    rw [ext_none i _ ex,ext_none i _ ex,map_zero]

/-- A smooth function which transforms by the affine action of a cocycle. -/
theorem exists_affine (N : Net Γ X W) (ρ : Γ →* (V →L[ℝ] V)) {z : Γ → V}
    (hz : ∀ g h, z (g*h) = ρ g (z h)+z g) : ∃ G : N.sect (lifted ρ z hz), ∀ p, (G.1 p).2 = 1 := by
  have hb : ∀ i, Bump (fun x => N.χ i x • ((0 : V),(1 : ℝ))) := fun i =>
    ⟨(N.χ_smooth i).smul contDiff_const,fun x hx => by
      beta_reduce
      rw [N.χ_off i fun h => hx (closedBall_subset_closedBall (by norm_num) h),zero_smul]⟩
  have one : (fun _ => (1 : ℝ)) ∈ N.sect (1 : Γ →* (ℝ →L[ℝ] ℝ)) :=
    ⟨fun i => contDiffOn_const,fun g p => rfl⟩
  let G : N.sect (lifted ρ z hz) := ∑ i, ⟨N.av (lifted ρ z hz) i _,av_mem (hb i)⟩
  refine ⟨G,fun p => ?_⟩
  have e : G.1 p = ∑ i, N.av (lifted ρ z hz) i (fun x => N.χ i x • ((0 : V),(1 : ℝ))) p := by
    change (∑ i, (⟨N.av (lifted ρ z hz) i _,av_mem (hb i)⟩ : N.sect (lifted ρ z hz)) :
      N.sect (lifted ρ z hz)).1 p = _
    rw [Submodule.coe_sum,Finset.sum_apply]
  have h := sum_part one p
  rw [← h,e]
  change ContinuousLinearMap.snd ℝ V ℝ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [av_map (σ' := 1) (ContinuousLinearMap.snd ℝ V ℝ) (fun g v => rfl)]
  rfl

/-- The bounds of all orders for an equation with a small term of order zero. -/
theorem all_orders {T : N.sect σ →ₗ[ℝ] N.sect σ} (h : Low T) (M : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    ∃ D, ∀ (u f : N.sect σ) (ε : ℝ), |ε| ≤ 1 → (N.Lap σ+T) u = ε • u+f → N.nm σ 0 u ≤ M →
      (∀ k, N.nm σ k f ≤ B k) → N.nm σ k u ≤ D := by
  induction k with
  | zero => exact ⟨M,fun u f ε _ _ h _ => h⟩
  | succ k ih =>
    obtain ⟨D,hD⟩ := ih
    obtain ⟨C,C0,hC⟩ := elliptic_low h k one_pos
    refine ⟨D+B k+C*D,fun u f ε hε eq bu bf => (hC u).trans ?_⟩
    have b := hD u f ε hε eq bu bf
    have Q0 : 0 ≤ N.nm σ k u := apply_nonneg _ _
    rw [eq,one_mul]
    refine add_le_add ((map_add_le_add _ _ _).trans (add_le_add ?_ (bf k)))
      (mul_le_mul_of_nonneg_left b C0)
    rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left Q0 hε).trans b

/-- The limit of solutions of equations whose term of order zero tends to zero. -/
theorem limit_eq [FiniteDimensional ℝ V] {T : N.sect σ →ₗ[ℝ] N.sect σ} (h : Low T)
    (𝒰 : Ultrafilter ℕ) {u f : ℕ → N.sect σ} {ε : ℕ → ℝ} {f₀ : N.sect σ} {M : ℝ} {B : ℕ → ℝ}
    (hε : ∀ m, |ε m| ≤ 1) (lim : Tendsto ε 𝒰 (𝓝 0))
    (eq : ∀ m, (N.Lap σ+T) (u m) = ε m • u m+f m) (bu : ∀ m, N.nm σ 0 (u m) ≤ M)
    (bf : ∀ m k, N.nm σ k (f m) ≤ B k)
    (hf : Tendsto (fun m => N.nm σ 0 (f m-f₀)) 𝒰 (𝓝 0)) :
    ∃ v, (∀ k, Tendsto (fun m => N.nm σ k (u m-v)) 𝒰 (𝓝 0)) ∧ (N.Lap σ+T) v = f₀ := by
  obtain ⟨v,hv⟩ := compact_nm 𝒰 u fun k => by
    obtain ⟨D,hD⟩ := all_orders h M B k
    exact ⟨D,fun m => hD _ _ _ (hε m) (eq m) (bu m) (bf m)⟩
  refine ⟨v,hv,sub_eq_zero.mp (nm_sep ?_)⟩
  obtain ⟨A,A0,hA⟩ := low_bound h
  have M0 : 0 ≤ M := (apply_nonneg _ _).trans (bu 0)
  have l := ((hv 2).const_mul A).add ((lim.abs.mul_const M).add hf)
  rw [mul_zero,abs_zero,zero_mul,add_zero,add_zero] at l
  refine ge_of_tendsto l (Eventually.of_forall fun m => ?_)
  have e : (N.Lap σ+T) v-f₀ = -((N.Lap σ+T) (u m-v))+(ε m • u m+(f m-f₀)) := by
    rw [map_sub,eq]; abel
  rw [e]
  refine (map_add_le_add _ _ _).trans (add_le_add ?_ ((map_add_le_add _ _ _).trans
    (add_le_add ?_ le_rfl)))
  · rw [map_neg_eq_map]; exact hA _
  · rw [map_smul_eq_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bu m) (abs_nonneg _)
end Net

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P)

open Form Net

/-- Every cocycle has a primitive which satisfies the harmonic equation. -/
theorem Metric.exists_solution [Nonempty X] (hM : M.Flat) {z : Γ → E}
    (hz : ∀ g h, z (g*h) = P.ρ g (z h)+z g) : ∃ F : X → E, K.Smooth F ∧
      (∀ g p, F (g • p) = P.ρ g (F p)+z g) ∧ ∀ p, M.box F p = 0 := by
  obtain ⟨s⟩ := K.exists_scale
  obtain ⟨G,hG⟩ := s.net.exists_affine P.ρ hz
  have sG := (s.mem_sect.mp G.2).1
  set F₀ : X → E := fun p => (G.1 p).1 with hF₀
  have sF : K.Smooth F₀ := sG.map (ContinuousLinearMap.fst ℝ E ℝ)
  have mF : ∀ g p, F₀ (g • p) = P.ρ g (F₀ p)+z g := fun g p => by
    have := congrArg Prod.fst (G.2.2 g p)
    rw [lifted_apply,hG,one_smul] at this
    exact this
  have aF : K.Affine P.ρ F₀ := ⟨sF,fun g => ⟨z g,mF g⟩⟩
  set f := M.boxS s aF with hf
  have low := M.drift_low s
  let ε : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have ε0 : ∀ n, 0 < ε n := fun n => by positivity
  have ε1 : ∀ n, |ε n| ≤ 1 := fun n => by
    rw [abs_of_pos (ε0 n)]
    exact (div_le_one (by positivity)).mpr (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                                               linarith)
  choose u hu using fun n => M.surj s hM (ε0 n) (-f)
  have eq : ∀ n, (s.net.Lap P.ρ+M.drift s) (u n) = ε n • u n+(-f) := fun n => by
    rw [M.lap_drift,← hu n]
    change M.boxL s (u n) = ε n • u n+(M.boxL s (u n)+(-ε n) • u n)
    module
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have at' : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  by_cases b : ∃ M₀, ∀ n, ∃ m ≥ n, s.net.nm P.ρ 0 (u m) ≤ M₀
  · obtain ⟨M₀,hM₀⟩ := b
    choose m hm bm using hM₀
    have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
    obtain ⟨v,-,ev⟩ := limit_eq low 𝒰 (u := fun n => u (m n)) (f := fun _ => -f)
      (ε := fun n => ε (m n)) (f₀ := -f) (B := fun k => s.net.nm P.ρ k (-f)) (fun n => ε1 _)
      ((lim.comp tm).mono_left at') (fun n => eq _) bm (fun _ _ => le_rfl) (by
        simp only [sub_self,map_zero]; exact tendsto_const_nhds)
    have hv := s.affine v
    refine ⟨fun p => F₀ p+v.1 p,(aF.add hv).smooth,fun g p => ?_,fun p => ?_⟩
    · beta_reduce
      rw [mF,v.2.2,map_add]; abel
    · rw [M.box_add sF hv.smooth]
      rw [M.lap_drift] at ev
      have := congrArg (fun w : s.net.sect P.ρ => w.1 p) ev
      change M.box v.1 p = -(M.box F₀ p) at this
      rw [this,add_neg_cancel]
  · exfalso
    push Not at b
    choose n hn using b
    let m : ℕ → ℕ := fun j => max (n ((j : ℝ)+1)) j
    let r : ℕ → ℝ := fun j => s.net.nm P.ρ 0 (u (m j))
    have hr : ∀ j : ℕ, (j : ℝ)+1 < r j := fun j => hn _ _ (le_max_left _ _)
    have r0 : ∀ j, 0 < r j := fun j => lt_trans (by positivity) (hr j)
    have tm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => le_max_right _ _) tendsto_id
    let w : ℕ → s.net.sect P.ρ := fun j => (r j)⁻¹ • u (m j)
    have nw : ∀ j, s.net.nm P.ρ 0 (w j) = 1 := fun j => by
      change s.net.nm P.ρ 0 ((r j)⁻¹ • u (m j)) = 1
      rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (r0 j))]
      exact inv_mul_cancel₀ (r0 j).ne'
    have ri : ∀ j, (r j)⁻¹ ≤ ε j := fun j => by
      change (r j)⁻¹ ≤ 1/((j : ℝ)+1)
      rw [one_div]; exact inv_anti₀ (by positivity) (hr j).le
    have small : ∀ j k, s.net.nm P.ρ k ((r j)⁻¹ • (-f)) ≤ ε j*s.net.nm P.ρ k (-f) := fun j k => by
      rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (r0 j))]
      exact mul_le_mul_of_nonneg_right (ri j) (apply_nonneg _ _)
    obtain ⟨v,hv,ev⟩ := limit_eq low 𝒰 (u := w) (f := fun j => (r j)⁻¹ • (-f))
      (ε := fun j => ε (m j)) (f₀ := 0) (M := 1) (B := fun k => s.net.nm P.ρ k (-f))
      (fun j => ε1 _) ((lim.comp tm).mono_left at') (fun j => by
        change (s.net.Lap P.ρ+M.drift s) ((r j)⁻¹ • u (m j)) = ε (m j) • (r j)⁻¹ • u (m j)+_
        rw [map_smul,eq,smul_add,smul_comm]) (fun j => (nw j).le) (fun j k => (small j k).trans
          (mul_le_of_le_one_left (apply_nonneg _ _) ((le_abs_self _).trans (ε1 j)))) (by
        refine squeeze_zero (fun _ => apply_nonneg _ _) (fun j => ?_)
          (((lim.mul_const (s.net.nm P.ρ 0 (-f))).mono_left at').trans (by rw [zero_mul]))
        rw [sub_zero]; exact small j 0)
    have sv := s.affine v
    have bv : ∀ p, M.box v.1 p = 0 := fun p => by
      rw [M.lap_drift] at ev
      exact congrArg (fun w : s.net.sect P.ρ => w.1 p) ev
    obtain ⟨p₀⟩ := ‹Nonempty X›
    set a := v.1 p₀ with ha
    have const : ∀ p, v.1 p = a := fun p => M.rigid sv.smooth v.2.2 bv p p₀
    have inv : ∀ g, P.ρ g a = a := fun g => by
      have := v.2.2 g p₀
      rw [const] at this
      exact this.symm
    have v1 : 1 ≤ s.net.nm P.ρ 0 v := by
      have l := (hv 0).add_const (s.net.nm P.ρ 0 v)
      rw [zero_add] at l
      refine ge_of_tendsto l (Eventually.of_forall fun j => ?_)
      rw [← nw j]
      calc s.net.nm P.ρ 0 (w j) = s.net.nm P.ρ 0 ((w j-v)+v) := by rw [sub_add_cancel]
        _ ≤ _ := map_add_le_add _ _ _
    have a0 : a ≠ 0 := fun z => by
      have : v = 0 := Subtype.ext (funext fun p => (const p).trans z)
      rw [this,map_zero] at v1
      exact absurd v1 (by norm_num)
    have pa : 0 < ‖a‖ := norm_pos_iff.mpr a0
    -- the directions are close to the invariant vector
    let H := M.toSect s
    obtain ⟨C,C0,hC⟩ := exists_low (G := H) M.pos
    set A := s.net.nm P.twist 0 H
    have A0 : 0 ≤ A := apply_nonneg _ _
    obtain ⟨j,hj⟩ : ∃ j, C*(A*‖a‖*s.net.nm P.ρ 0 (w j-v)) < ‖a‖^2 := by
      have l := ((hv 0).const_mul (A*‖a‖)).const_mul C
      rw [mul_zero,mul_zero] at l
      exact (l.eventually (gt_mem_nhds (by positivity : 0 < ‖a‖^2))).exists
    have pos : ∀ p, 0 < ⟪op (M.H p) a,(w j).1 p⟫ := by
      intro p
      obtain ⟨g,i,x,hx,rfl⟩ := s.net.cover p
      have hx2 : x ∈ closedBall (0 : K.E) 2 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num) hx)
      have mv : ⟪op (M.H (g • s.net.c i x)) a,(w j).1 (g • s.net.c i x)⟫ =
          ⟪op (M.H (s.net.c i x)) a,(w j).1 (s.net.c i x)⟫ := by
        have := M.form_move g (s.net.c i x) a ((w j).1 (s.net.c i x))
        rw [inv] at this
        rw [(w j).2.2]; exact this
      rw [mv]
      set q := s.net.c i x
      have h₁ : ‖a‖^2 ≤ C*⟪op (M.H q) a,a⟫ := hC i x hx2 a
      have h₂ : ‖(w j).1 q-a‖ ≤ s.net.nm P.ρ 0 (w j-v) := by
        have := (nm_spec (w j-v) 0 i).point hx2
        change ‖(w j).1 q-v.1 q‖ ≤ _ at this
        rwa [const] at this
      have h₃ : ‖op (M.H q)‖ ≤ A := (nm_spec H 0 i).point hx2
      have h₄ : -(A*‖a‖*s.net.nm P.ρ 0 (w j-v)) ≤ ⟪op (M.H q) a,(w j).1 q-a⟫ := by
        refine le_trans (neg_le_neg ?_) (abs_le.mp (abs_real_inner_le_norm _ _)).1
        calc ‖op (M.H q) a‖*‖(w j).1 q-a‖ ≤ (‖op (M.H q)‖*‖a‖)*‖(w j).1 q-a‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ _ := by gcongr
      have e : ⟪op (M.H q) a,(w j).1 q⟫ = ⟪op (M.H q) a,a⟫+⟪op (M.H q) a,(w j).1 q-a⟫ := by
        rw [← inner_add_right,add_sub_cancel]
      rw [e]
      refine (mul_pos_iff_of_pos_left C0).mp ?_
      rw [mul_add]
      have := mul_le_mul_of_nonneg_left h₄ C0.le
      linarith
    have aU := s.affine (u (m j))
    have aS := aF.add aU
    have box : ∀ p, M.box (fun p => F₀ p+(u (m j)).1 p) p = (ε (m j)*r j) • (w j).1 p := fun p => by
      rw [M.box_add sF aU.smooth]
      have h := congrArg (fun w : s.net.sect P.ρ => w.1 p) (eq (m j))
      rw [M.lap_drift] at h
      change M.box (u (m j)).1 p = ε (m j) • (u (m j)).1 p+(-(M.box F₀ p)) at h
      rw [h]
      change _ = (ε (m j)*r j) • (r j)⁻¹ • (u (m j)).1 p
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ (r0 j).ne',mul_one]; abel
    have slope0 : ∀ p, K.slope v.1 p 0 = 0 := fun p => by
      have : (fun x => v.1 (K.c p x)) = fun _ => a := funext fun x => const _
      rw [ClosedHermitianForm.slope,this]; exact fderiv_const_apply a
    have d : ∀ p, 0 < (M.pairing sv.smooth v.2.2 aS).div p := fun p => by
      rw [M.pairing_div,box,slope0,real_inner_smul_right,const,Finset.sum_eq_zero fun k _ => by
        rw [zero_apply,map_zero,inner_zero_left],zero_add]
      exact mul_pos (mul_pos (ε0 _) (r0 j)) (pos p)
    exact (d p₀).ne' ((M.pairing sv.smooth v.2.2 aS).vanish (fun p => (d p).le) p₀)
end ClosedHermitianForm

end LeanK6.PeriodMaps.Harmonic.Elliptic
end
