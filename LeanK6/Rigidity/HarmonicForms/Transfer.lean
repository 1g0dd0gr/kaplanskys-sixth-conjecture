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

public import LeanK6.Rigidity.HarmonicForms.Net

@[expose] public section

set_option autoImplicit false

/-! §4.1. The seminorms on the smooth equivariant functions, the passage
from one chart to another, and the elliptic estimate. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

theorem Below.congr_at {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {B : Set W} {f g : W → V} {M : ℝ}
    (h : Below k B f M) (e : ∀ x ∈ B, g =ᶠ[𝓝 x] f) : Below k B g M := fun j hj x hx => by
  rw [((e x hx).iteratedFDeriv ℝ j).self_of_nhds]; exact h j hj x hx

namespace Net
variable {Γ X W : Type} [Group Γ] [MulAction Γ X] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (N : Net Γ X W)

/-- The derivatives of a function in one chart are bounded by those in
another chart, with a uniform constant. -/
theorem transfer (i j : N.ι) (g : Γ) (k : ℕ) : ∃ T, 1 ≤ T ∧ ∀ y ∈ closedBall (0 : W) 3,
    ∀ x ∈ closedBall (0 : W) 3, N.c j y = g • N.c i x →
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : W → V),
        ContDiffOn ℝ ∞ v (ball 0 4) →
        (∀ᶠ z in 𝓝 y, ∀ x' ∈ ball (0 : W) 4, N.c j z = g • N.c i x' → w z = v x') →
        ∀ M, Below k {x} v M → Below k {y} w (T*M) := by
  have three : closedBall (0 : W) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  refine (isCompact_closedBall (0 : W) 3).induction_on
    (p := fun S : Set W => ∃ T, 1 ≤ T ∧ ∀ y ∈ S, ∀ x ∈ closedBall (0 : W) 3,
      N.c j y = g • N.c i x →
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (v w : W → V),
        ContDiffOn ℝ ∞ v (ball 0 4) →
        (∀ᶠ z in 𝓝 y, ∀ x' ∈ ball (0 : W) 4, N.c j z = g • N.c i x' → w z = v x') →
        ∀ M, Below k {x} v M → Below k {y} w (T*M)) ?_ ?_ ?_ ?_
  · exact ⟨1,le_rfl,fun y hy => hy.elim⟩
  · rintro S S' sub ⟨T,T1,hT⟩
    exact ⟨T,T1,fun y hy => hT y (sub hy)⟩
  · rintro S S' ⟨T,T1,hT⟩ ⟨T',T1',hT'⟩
    refine ⟨max T T',T1.trans (le_max_left _ _),?_⟩
    rintro y (hy | hy) x hx e V _ _ v w hv hw M hM
    · exact (hT y hy x hx e V v w hv hw M hM).mono le_rfl subset_rfl
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM.nonneg rfl))
    · exact (hT' y hy x hx e V v w hv hw M hM).mono le_rfl subset_rfl
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hM.nonneg rfl))
  · intro y hy
    by_cases ex : ∃ x ∈ closedBall (0 : W) 3, N.c j y = g • N.c i x
    swap
    · push Not at ex
      refine ⟨_,mem_nhdsWithin_of_mem_nhds (N.closed i j g y (three hy) ex),1,le_rfl,?_⟩
      intro z hz x hx e
      exact (hz x hx e).elim
    obtain ⟨x,hx,e⟩ := ex
    obtain ⟨φ,U,oU,yU,U4,-,sφ,maps,eq,-⟩ := N.change i j g x (three hx) y (three hy) e
    obtain ⟨δ,pδ,hδ⟩ := nhds_basis_closedBall.mem_iff.mp (oU.mem_nhds yU)
    obtain ⟨D,D1,hD⟩ := exists_below (isCompact_closedBall y δ) oU hδ sφ k
    refine ⟨closedBall y δ,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y pδ),
      k.factorial*D^k,?_,?_⟩
    · have h₁ : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.succ_le_of_lt k.factorial_pos
      exact one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ D1)
    intro z hz x' hx' e' V _ _ v w hv hw M hM
    have zU := hδ hz
    obtain ⟨a,ae⟩ := (N.chart i).orbit _ (maps zU) _ (three hx')
      (smul_left_cancel g ((eq z zU).symm.trans e'))
    let α := (N.chart i).turn a
    have comp : ContDiffOn ℝ ∞ (v ∘ α) (ball 0 4) :=
      hv.comp α.contDiff.contDiffOn (fun _ h => ((N.chart i).mem a).mpr h)
    have bound : Below k {φ z} (v ∘ α) M := by
      intro n hn b bq
      obtain rfl : b = φ z := bq
      rw [α.norm_iteratedFDeriv_comp_right]
      exact hM n hn _ ae.symm
    have h₁ := Below.comp (k := k) (B := {z}) (U := U) oU (singleton_subset_iff.mpr zU)
      isOpen_ball comp sφ maps (A := {φ z}) (fun q (hq : q = z) => by rw [hq]; rfl)
      bound D1 (hD.mono le_rfl (singleton_subset_iff.mpr hz) le_rfl)
    have h₂ : Below k {z} w (k.factorial*M*D^k) := h₁.congr_at fun q (hq : q = z) => by
      rw [hq]
      filter_upwards [hw,oU.mem_nhds zU] with q h₁ h₂
      exact h₁ _ (((N.chart i).mem a).mpr (maps h₂))
        (by rw [(N.chart i).fixed a _ (maps h₂)]; exact eq q h₂)
    exact h₂.mono le_rfl subset_rfl (by rw [mul_right_comm])

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Γ →* (V →L[ℝ] V)}

/-- The least common bound for the derivatives up to order `k`. -/
def size (k : ℕ) (u : X → V) : ℝ :=
  sInf {M | 0 ≤ M ∧ ∀ i, Below k (closedBall 0 2) (fun x => u (N.c i x)) M}

variable {N}

theorem size_le {k : ℕ} {u : X → V} {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ i, Below k (closedBall 0 2) (fun x => u (N.c i x)) M) : N.size k u ≤ M :=
  csInf_le ⟨0,fun _ h => h.1⟩ ⟨M0,h⟩

theorem size_nonneg (k : ℕ) (u : X → V) : 0 ≤ N.size k u :=
  Real.sInf_nonneg fun _ h => h.1

theorem two_sub : closedBall (0 : W) 2 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)

theorem size_spec {u : X → V} (hu : u ∈ N.sect ρ) (k : ℕ) (i : N.ι) :
    Below k (closedBall 0 2) (fun x => u (N.c i x)) (N.size k u) := by
  have each := fun i => exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub (hu.1 i) k
  choose M M1 hM using each
  have ne : {M | 0 ≤ M ∧ ∀ i, Below k (closedBall 0 2) (fun x => u (N.c i x)) M}.Nonempty := by
    refine ⟨∑ i, M i,Finset.sum_nonneg fun i _ => zero_le_one.trans (M1 i),fun i => ?_⟩
    exact (hM i).mono le_rfl subset_rfl (Finset.single_le_sum
      (fun i _ => zero_le_one.trans (M1 i)) (Finset.mem_univ i))
  exact fun j hj x hx => le_csInf ne fun M hM => hM.2 i j hj x hx

variable (N ρ) in
/-- The seminorm of order `k`. -/
def nm (k : ℕ) : Seminorm ℝ (N.sect ρ) :=
  Seminorm.ofSMulLE (fun u => N.size k u.1)
    (le_antisymm (size_le le_rfl fun i => by
      intro j _ x _
      change ‖iteratedFDeriv ℝ j (fun _ : W => (0 : V)) x‖ ≤ 0
      simp) (size_nonneg _ _))
    (fun u v => size_le (add_nonneg (size_nonneg _ _) (size_nonneg _ _)) fun i =>
      (size_spec u.2 k i).add isOpen_ball two_sub (u.2.1 i) (v.2.1 i) (size_spec v.2 k i))
    (fun r u => size_le (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) fun i =>
      (size_spec u.2 k i).smul isOpen_ball two_sub r (u.2.1 i))

theorem nm_spec (u : N.sect ρ) (k : ℕ) (i : N.ι) :
    Below k (closedBall 0 2) (fun x => u.1 (N.c i x)) (N.nm ρ k u) := size_spec u.2 k i

theorem nm_le {u : N.sect ρ} {k : ℕ} {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ i, Below k (closedBall 0 2) (fun x => u.1 (N.c i x)) M) : N.nm ρ k u ≤ M :=
  size_le M0 h

theorem nm_mono {k k' : ℕ} (h : k ≤ k') (u : N.sect ρ) : N.nm ρ k u ≤ N.nm ρ k' u :=
  nm_le (apply_nonneg _ _) fun i => (nm_spec u k' i).mono h subset_rfl le_rfl

/-- Bounds on the unit balls of the charts give bounds on larger balls. -/
theorem spread (ρ : Γ →* (V →L[ℝ] V)) (k : ℕ) : ∃ T, 1 ≤ T ∧ ∀ u ∈ N.sect ρ, ∀ M,
    (∀ i, Below k (closedBall 0 1) (fun x => u (N.c i x)) M) →
      ∀ i, Below k (closedBall 0 3) (fun x => u (N.c i x)) (T*M) := by
  classical
  have three : closedBall (0 : W) 3 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  choose T T1 hT using fun (q : N.ι × N.ι × Γ) => N.transfer q.1 q.2.1 q.2.2 k
  let F : Finset (N.ι × N.ι × Γ) := Finset.univ.biUnion fun q : N.ι × N.ι =>
    (N.finite q.1 q.2).toFinset.image fun g => (q.1,q.2,g)
  have term : ∀ q ∈ F, 0 ≤ T q*‖ρ q.2.2‖ := fun q _ =>
    mul_nonneg (zero_le_one.trans (T1 q)) (norm_nonneg _)
  refine ⟨1+∑ q ∈ F, T q*‖ρ q.2.2‖,le_add_of_nonneg_right (Finset.sum_nonneg term),?_⟩
  intro u hu M hM j m hm y hy
  obtain ⟨g,i,x,hx,e⟩ := N.cover (N.c j y)
  have hx' : x ∈ closedBall (0 : W) 1 := ball_subset_closedBall hx
  have x3 : x ∈ closedBall (0 : W) 3 := closedBall_subset_closedBall (by norm_num) hx'
  have M0 := (hM i).nonneg hx'
  have mem : (i,j,g) ∈ F := by
    refine Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_image.mpr ⟨g,?_,rfl⟩⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨x,three x3,y,three hy,e.symm⟩
  have h₁ : Below k {x} (fun z => ρ g (u (N.c i z))) (‖ρ g‖*M) :=
    ((hM i).mono le_rfl (singleton_subset_iff.mpr hx') le_rfl).map isOpen_ball
      (singleton_subset_iff.mpr (three x3)) (ρ g) (hu.1 i)
  have h₂ := hT (i,j,g) y hy x x3 e.symm V (fun z => ρ g (u (N.c i z))) (fun z => u (N.c j z))
    ((ρ g).contDiff.comp_contDiffOn (hu.1 i))
    (Eventually.of_forall fun z x' _ e' => by
      rw [e']; exact hu.2 g _) _ h₁
  refine (h₂ m hm y rfl).trans ?_
  have s := Finset.single_le_sum term mem
  calc T (i,j,g)*(‖ρ g‖*M) = T (i,j,g)*‖ρ g‖*M := by ring
    _ ≤ (1+∑ q ∈ F, T q*‖ρ q.2.2‖)*M := mul_le_mul_of_nonneg_right (by
      have s' : T (i,j,g)*‖ρ g‖ ≤ ∑ q ∈ F, T q*‖ρ q.2.2‖ := s
      linarith) M0

/-- The elliptic estimate. -/
theorem elliptic (ρ : Γ →* (V →L[ℝ] V)) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧
    ∀ u : N.sect ρ, N.nm ρ (k+1) u ≤ ε*N.nm ρ k (N.Lap ρ u)+C*N.nm ρ k u := by
  obtain ⟨T,T1,hT⟩ := N.spread ρ (k+1)
  have T0 : 0 < T := zero_lt_one.trans_le T1
  set K := ∑ i, (N.κ i)⁻¹ with hK
  have κ0 : ∀ i, 0 < (N.κ i)⁻¹ := fun i => inv_pos.mpr (N.pos i)
  have K0 : 0 ≤ K := Finset.sum_nonneg fun i _ => (κ0 i).le
  set ε' := min (1/(2*T)) (ε/(2*T*(K+1))) with hε'
  have pε' : 0 < ε' := by positivity
  have each := fun i => interior (isOpen_ball (x := (0 : W)) (ε := 4)) two_sub one_pos
    (A := closedBall 0 1) (B := closedBall 0 2) (fun x hx => by
      refine closedBall_subset_closedBall' ?_
      have := mem_closedBall.mp hx
      linarith) (N.smooth i)
    (Λ := N.Λ) ⟨fun x hx => (N.mild i).symm x (closedBall_subset_closedBall (by norm_num) hx),
      fun x hx => (N.mild i).low x (closedBall_subset_closedBall (by norm_num) hx),
      fun x hx => (N.mild i).up x (closedBall_subset_closedBall (by norm_num) hx),
      fun x hx y hy => (N.mild i).lip x (closedBall_subset_closedBall (by norm_num) hx) y
        (closedBall_subset_closedBall (by norm_num) hy),(N.mild i).nonneg⟩
    (fun k => by
      obtain ⟨M,M1,hM⟩ := exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub
        (N.smooth i) k
      exact ⟨M,zero_le_one.trans M1,hM⟩) k ε' pε'
  choose C C0 hC using each
  set C' := ∑ i, C i with hC'
  have C0' : 0 ≤ C' := Finset.sum_nonneg fun i _ => C0 i
  refine ⟨2*T*C',by positivity,fun u => ?_⟩
  set P := N.nm ρ k (N.Lap ρ u)
  set Q := N.nm ρ (k+1) u
  set R := N.nm ρ k u
  have P0 : 0 ≤ P := apply_nonneg _ _
  have Q0 : 0 ≤ Q := apply_nonneg _ _
  have R0 : 0 ≤ R := apply_nonneg _ _
  have h₁ : ∀ i, Below (k+1) (closedBall 0 1) (fun x => u.1 (N.c i x)) (ε'*(K*P+Q)+C'*R) := by
    intro i
    have h₂ : Below k (closedBall 0 2) (lapl (N.a i) fun x => u.1 (N.c i x)) ((N.κ i)⁻¹*P) := by
      have h₃ := (nm_spec (N.Lap ρ u) k i).smul isOpen_ball two_sub (N.κ i)⁻¹ ((N.Lap ρ u).2.1 i)
      rw [abs_of_pos (κ0 i)] at h₃
      refine h₃.congr isOpen_ball two_sub fun x hx => ?_
      change _ = (N.κ i)⁻¹ • N.lap u.1 (N.c i x)
      rw [lap_chart u.2 i hx,smul_smul,inv_mul_cancel₀ (N.pos i).ne',one_smul]
    refine (hC i V (fun x => u.1 (N.c i x)) (u.2.1 i) Q _ R (nm_spec u (k+1) i) h₂
      (nm_spec u k i)).mono le_rfl subset_rfl ?_
    have s₁ : (N.κ i)⁻¹ ≤ K := Finset.single_le_sum (f := fun i => (N.κ i)⁻¹)
      (fun i _ => (κ0 i).le) (Finset.mem_univ i)
    have s₂ : C i ≤ C' := Finset.single_le_sum (f := C) (fun i _ => C0 i) (Finset.mem_univ i)
    gcongr
  have h₂ : Q ≤ T*(ε'*(K*P+Q)+C'*R) := nm_le (by positivity) fun i =>
    (hT u.1 u.2 _ h₁ i).mono le_rfl (closedBall_subset_closedBall (by norm_num)) le_rfl
  have e₁ : T*ε'*Q ≤ 1/2*Q := by
    refine mul_le_mul_of_nonneg_right ?_ Q0
    calc T*ε' ≤ T*(1/(2*T)) := mul_le_mul_of_nonneg_left (min_le_left _ _) T0.le
      _ = 1/2 := by field_simp
  have e₂ : T*ε'*(K*P) ≤ ε/2*P := by
    calc T*ε'*(K*P) ≤ T*(ε/(2*T*(K+1)))*(K*P) := by
          have := min_le_right (1/(2*T)) (ε/(2*T*(K+1)))
          gcongr
      _ = ε/2*(K/(K+1))*P := by field_simp
      _ ≤ ε/2*1*P := by
          have : K/(K+1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          gcongr
      _ = _ := by ring
  have e₃ : T*(ε'*(K*P+Q)+C'*R) = T*ε'*(K*P)+T*ε'*Q+T*C'*R := by ring
  rw [e₃] at h₂
  linarith

/-- The operator is bounded with a loss of two derivatives. -/
theorem lap_bound (ρ : Γ →* (V →L[ℝ] V)) (k : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ u : N.sect ρ, N.nm ρ k (N.Lap ρ u) ≤ C*N.nm ρ (k+2) u := by
  choose Ma Ma1 hMa using fun i => exists_below (isCompact_closedBall (0 : W) 2) isOpen_ball two_sub
    (N.smooth i) k
  set E := fun i => N.κ i*(finrank ℝ W*(2^k*(2^k*Ma i))) with hE
  have E0 : ∀ i, 0 ≤ E i := fun i => by
    have := (N.pos i).le
    have := zero_le_one.trans (Ma1 i)
    simp only [hE]; positivity
  refine ⟨∑ i, E i,Finset.sum_nonneg fun i _ => E0 i,fun u => ?_⟩
  have Q0 : 0 ≤ N.nm ρ (k+2) u := apply_nonneg _ _
  refine nm_le (mul_nonneg (Finset.sum_nonneg fun i _ => E0 i) Q0) fun i => ?_
  set Q := N.nm ρ (k+2) u
  set v : W → V := fun x => u.1 (N.c i x)
  have hv : ContDiffOn ℝ ∞ v (ball 0 4) := u.2.1 i
  have hh : Below k (closedBall 0 2) (hess v) Q :=
    (below_succ.mp (below_succ.mp (nm_spec u (k+2) i)).2).2
  have term : ∀ b : W, ‖b‖ ≤ 1 →
      Below k (closedBall 0 2) (fun x => hess v x (N.a i x b) b) (2^k*(2^k*Ma i)*Q) := by
    intro b hb
    have h₁ := below_apply isOpen_ball (N.smooth i) two_sub hb (hMa i)
    -- the bilinear evaluation
    have h₂ : Below k (closedBall 0 2) (fun x => hess v x (N.a i x b)) (2^k*Q*Ma i) := by
      have := Below.bilin (V₁ := W →L[ℝ] W →L[ℝ] V) (V₂ := W) (V₃ := W →L[ℝ] V) isOpen_ball two_sub
        (ContinuousLinearMap.id ℝ (W →L[ℝ] W →L[ℝ] V)) (smooth_hess isOpen_ball hv)
        (smooth_apply isOpen_ball (N.smooth i) b) hh h₁
      intro j hj x hx
      refine (this j hj x hx).trans ?_
      have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := W →L[ℝ] W →L[ℝ] V)
      have := zero_le_one.trans (Ma1 i)
      calc _ ≤ 1*2^k*Q*Ma i := by gcongr
        _ = _ := by ring
    have h₃ := below_apply isOpen_ball ((smooth_hess isOpen_ball hv).clm_apply
      (smooth_apply isOpen_ball (N.smooth i) b)) two_sub hb h₂
    refine h₃.mono le_rfl subset_rfl ?_
    have : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have := zero_le_one.trans (Ma1 i)
    calc 2^k*Q*Ma i = 1*(2^k*Ma i)*Q := by ring
      _ ≤ _ := by gcongr
  have sum := Below.sum isOpen_ball two_sub (Finset.univ) (fun b _ =>
    ((smooth_hess isOpen_ball hv).clm_apply (smooth_apply isOpen_ball (N.smooth i)
      (stdOrthonormalBasis ℝ W b))).clm_apply contDiffOn_const) fun b _ =>
        term (stdOrthonormalBasis ℝ W b) ((stdOrthonormalBasis ℝ W).norm_eq_one b).le
  have sm := sum.smul isOpen_ball two_sub (N.κ i) (smooth_lapl isOpen_ball (N.smooth i) hv)
  have key := sm.congr isOpen_ball two_sub (g := fun x => (N.Lap ρ u).1 (N.c i x))
    fun x hx => lap_chart u.2 i hx
  refine key.mono le_rfl subset_rfl ?_
  rw [abs_of_pos (N.pos i)]
  calc N.κ i*∑ b : Fin (finrank ℝ W), 2^k*(2^k*Ma i)*Q = E i*Q := by
        simp [hE]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ => E0 i) (Finset.mem_univ i)) Q0

end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
