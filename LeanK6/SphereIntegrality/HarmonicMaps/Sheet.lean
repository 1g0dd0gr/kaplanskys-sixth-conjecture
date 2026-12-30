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

public import LeanK6.SphereIntegrality.HarmonicMaps.Steps

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The sheets of a harmonic map at a point

At a point the blocks of a local form are grouped by the first derivative of
their weights. A group is a sheet: a multiplicity and a smooth function, the sum
of the volumes. Near the point the sheets of other points refine these sheets,
with exact equality of the sums of the derivatives (`Sheets.refine`). -/
noncomputable section
namespace HarmonicMaps
open Filter Topology Metric Set Module Finset DirectSum
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Type} [NormedField K] [IsUltrametricDist K] {W : Type} [AddCommGroup W] [Module K W] {n : ℕ}

/-- The data of a local form with smooth volumes. -/
structure Form (u : E → Bld K W n) (y : E) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  V : ι → Submodule K W
  hV : IsInternal V
  κ : ι → ℕ
  β : ∀ a, Basis (Fin (κ a)) K (V a)
  along : ∀ᶠ x in 𝓝 y, Along hV κ (u x)
  near : ∀ ε > 0, ∃ r > 0, ∀ x ∈ ball y r, ∀ x' ∈ ball y r,
    dist (u x) (u x')^2 ≤ ∑ a, (κ a : ℝ)⁻¹*(bvol β (u x).val a-bvol β (u x').val a)^2+(ε*‖x-x'‖)^2
  smooth : ∀ a, ContDiffAt ℝ ∞ (fun x => bvol β (u x).val a) y

attribute [instance] Form.fin Form.dec

variable {u : E → Bld K W n} {y : E}

/-- The volume of a block. -/
def Form.S (F : Form u y) (a : F.ι) (x : E) : ℝ := bvol F.β (u x).val a

/-- The weights of a form at a nearby point. -/
def Form.wt (F : Form u y) (a : F.ι) (x : E) : E →L[ℝ] ℝ := (F.κ a : ℝ)⁻¹•fderiv ℝ (F.S a) x

theorem Form.diff (F : Form u y) : ∀ᶠ x in 𝓝 y, ∀ a, HasFDerivAt (F.S a) (fderiv ℝ (F.S a) x) x :=
  eventually_all.mpr fun a => (((F.smooth a).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
    fun x hx => (hx.differentiableAt (by simp)).hasFDerivAt

theorem Form.wt_cont (F : Form u y) (a : F.ι) : ContinuousAt (F.wt a) y := by
  have h : ContinuousAt (fderiv ℝ (F.S a)) y := ((F.smooth a).fderiv_right (m := 0) (by simp)).continuousAt
  exact h.const_smul (F.κ a : ℝ)⁻¹

/-- The comparison of the form at a point with the form of a nearby point. -/
theorem Form.compare (F : Form u y) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ x in 𝓝 y, ∀ G : Form u x,
    ∃ π : (Σ a, Fin (G.κ a)) ≃ Σ a, Fin (F.κ a),
      (∀ a, ∑ j, G.wt (π.symm ⟨a,j⟩).1 x = fderiv ℝ (F.S a) x) ∧ ∀ i, ‖G.wt i.1 x-F.wt (π i).1 x‖ ≤ ε := by
  obtain ⟨r,r0,hr⟩ := F.near ε ε0
  filter_upwards [F.along.eventually_nhds,F.diff,ball_mem_nhds y r0] with x h₁ h₂ h₃ G
  have g := G.diff.self_of_nhds
  obtain ⟨π,p,q⟩ := refine_form F.hV G.hV F.β G.β (u := u) (y := x) (ε₀ := ε) h₁ G.along
    (by filter_upwards [isOpen_ball.mem_nhds h₃] with z hz using hr x h₃ z hz)
    (fun ε ε0 => by
      obtain ⟨s,s0,hs⟩ := G.near ε ε0
      filter_upwards [ball_mem_nhds x s0] with z hz using hs x (mem_ball_self s0) z hz)
    (p := fun a => fderiv ℝ (F.S a) x) (p' := fun a => fderiv ℝ (G.S a) x) h₂ g
  refine ⟨π,p,fun i => ContinuousLinearMap.opNorm_le_bound _ ε0.le fun h => ?_⟩
  have := (single_le_sum (f := fun i : Σ a, Fin (G.κ a) => ((G.κ i.1 : ℝ)⁻¹*fderiv ℝ (G.S i.1) x h-
    (F.κ (π i).1 : ℝ)⁻¹*fderiv ℝ (F.S (π i).1) x h)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (q h)
  exact abs_le_of_sq_le_sq this (by positivity)

/-- Multiplicities and functions. -/
structure Sheets (E : Type) where
  k : ℕ
  m : Fin k → ℕ
  Q : Fin k → E → ℝ

/-- The weight of a sheet. -/
def Sheets.wt (D : Sheets E) (l : Fin D.k) (x : E) : E →L[ℝ] ℝ := (D.m l : ℝ)⁻¹•fderiv ℝ (D.Q l) x

/-- The sheets are obtained from a local form by grouping. -/
structure Sheets.Of (D : Sheets E) (F : Form u y) (f : F.ι → Fin D.k) : Prop where
  mult : ∀ l, D.m l = ∑ a ∈ univ.filter fun a => f a = l, F.κ a
  sum : ∀ l, ∀ᶠ x in 𝓝 y, D.Q l x = ∑ a ∈ univ.filter fun a => f a = l, F.S a x
  pos : ∀ l, 0 < D.m l
  same : ∀ a, F.κ a ≠ 0 → F.wt a y = D.wt (f a) y
  inj : Function.Injective fun l => D.wt l y

/-- The sheets of a map at a point. -/
def Sheets.At (D : Sheets E) (u : E → Bld K W n) (y : E) : Prop := ∃ (F : Form u y) (f : F.ι → Fin D.k), D.Of F f

theorem Sheets.Of.fderiv {D : Sheets E} {F : Form u y} {f : F.ι → Fin D.k} (h : D.Of F f) :
    ∀ᶠ x in 𝓝 y, ∀ l, fderiv ℝ (D.Q l) x = ∑ a ∈ univ.filter fun a => f a = l, fderiv ℝ (F.S a) x := by
  filter_upwards [F.diff,(eventually_all.mpr h.sum).eventually_nhds] with x hx sx l
  rw [(show D.Q l =ᶠ[𝓝 x] fun x => ∑ a ∈ univ.filter fun a => f a = l, F.S a x from sx.mono fun z hz => hz l).fderiv_eq]
  exact (HasFDerivAt.fun_sum fun a _ => hx a).fderiv

theorem Sheets.Of.smooth {D : Sheets E} {F : Form u y} {f : F.ι → Fin D.k} (h : D.Of F f) (l : Fin D.k) :
    ContDiffAt ℝ ∞ (D.Q l) y := by
  exact (ContDiffAt.sum (f := fun a => F.S a) (s := univ.filter fun a => f a = l) fun a _ => F.smooth a).congr_of_eventuallyEq (h.sum l)

/-- Every local form gives sheets. -/
theorem Form.exists_sheets (n0 : 0 < n) (F : Form u y) : ∃ (D : Sheets E) (f : F.ι → Fin D.k), D.Of F f := by
  classical
  let vals : Finset (E →L[ℝ] ℝ) := (univ.filter fun a => F.κ a ≠ 0).image fun a => F.wt a y
  have ne : ∃ a, F.κ a ≠ 0 := by
    by_contra c
    push Not at c
    obtain ⟨b,-⟩ := (u y).2
    have e := (F.hV.collectedBasis F.β).indexEquiv b
    have : ∀ i : Σ a, Fin (F.κ a), False := fun ⟨a,j⟩ => absurd j.2 (by simp [c a])
    exact this (e.symm ⟨0,n0⟩)
  let e := vals.equivFin
  obtain ⟨a₀,ha₀⟩ := ne
  have mem : ∀ a, F.κ a ≠ 0 → F.wt a y ∈ vals := fun a ha => mem_image_of_mem _ (by simp [ha])
  let f : F.ι → Fin vals.card := fun a => if h : F.κ a ≠ 0 then e ⟨F.wt a y,mem a h⟩ else e ⟨F.wt a₀ y,mem a₀ ha₀⟩
  let D : Sheets E := ⟨vals.card,fun l => ∑ a ∈ univ.filter fun a => f a = l,F.κ a,
    fun l x => ∑ a ∈ univ.filter fun a => f a = l,F.S a x⟩
  have pos : ∀ l, 0 < D.m l := fun l => by
    obtain ⟨a,ha,e'⟩ := mem_image.mp (e.symm l).2
    have ha' := (mem_filter.mp ha).2
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨a,mem_filter.mpr ⟨Finset.mem_univ a,?_⟩,Nat.pos_of_ne_zero ha'⟩
    simp only [f]
    rw [dite_eq_left ha']
    exact (congrArg e (Subtype.ext e')).trans (e.apply_symm_apply l)
  have key : ∀ l, D.wt l y = (e.symm l).1 := fun l => by
    have d : fderiv ℝ (D.Q l) y = ∑ a ∈ univ.filter fun a => f a = l, fderiv ℝ (F.S a) y :=
      (HasFDerivAt.fun_sum fun a _ => F.diff.self_of_nhds a).fderiv
    have t : ∀ a ∈ univ.filter fun a => f a = l, fderiv ℝ (F.S a) y = (F.κ a : ℝ)•(e.symm l).1 := fun a ha => by
      by_cases z : F.κ a = 0
      · have : F.S a = fun _ => 0 := by
          funext x
          have hx : IsEmpty (Fin (F.κ a)) := by rw [z]; infer_instance
          obtain ⟨b,w,hb⟩ : ∃ (b : Basis (Fin (F.κ a)) K (F.V a)) (w : Fin (F.κ a) → ℝ), True := ⟨F.β a,0,trivial⟩
          have z' : ∀ v : F.V a, v = 0 := fun v => by rw [← (F.β a).sum_repr v]; exact Fintype.sum_empty _
          have : (fun v : F.V a => (u x).val v) = wnorm (F.β a) 0 := by
            funext v
            obtain ⟨b',w',h'⟩ := (u x).2
            rw [z' v,h']
            simp [wnorm]
          rw [Form.S,bvol,this,lvol_eq,Basis.det_self]; simp
        rw [this,z]; simp
      · have := (mem_filter.mp ha).2
        simp only [f] at this
        rw [dite_eq_left z] at this
        rw [← this,e.symm_apply_apply]
        change _ = _•((F.κ a : ℝ)⁻¹•_)
        rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr z),one_smul]
    rw [Sheets.wt,d,sum_congr rfl t,← sum_smul,smul_smul]
    have : (D.m l : ℝ) = ∑ a ∈ univ.filter fun a => f a = l, (F.κ a : ℝ) := Nat.cast_sum _ _
    rw [← this,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (pos l).ne'),one_smul]
  refine ⟨D,f,fun _ => rfl,fun _ => .of_forall fun _ => rfl,pos,fun a ha => ?_,fun l l' h => ?_⟩
  · rw [key]; simp only [f]; rw [dite_eq_left ha,e.symm_apply_apply]
  · beta_reduce at h
    rw [key,key] at h
    exact e.symm.injective (Subtype.ext h)

theorem regroup {I J M : Type} [Fintype I] [DecidableEq I] [AddCommMonoid M] [Fintype J] {κ : I → ℕ}
    (π : J ≃ Σ a, Fin (κ a)) (X : J → M) {P : I → M} (h : ∀ a, ∑ j, X (π.symm ⟨a,j⟩) = P a) {L : Type} [DecidableEq L]
    (φ : I → L) (l : L) : ∑ i ∈ univ.filter fun i => φ (π i).1 = l, X i = ∑ a ∈ univ.filter fun a => φ a = l, P a := by
  rw [sum_filter,sum_filter,← Equiv.sum_comp π.symm,Fintype.sum_sigma]
  refine sum_congr rfl fun a _ => ?_
  simp only [Equiv.apply_symm_apply]
  split_ifs
  · exact h a
  · exact sum_const_zero

/-- The sheets of a nearby point refine the sheets of the point. -/
theorem Sheets.At.refine {D : Sheets E} (h : D.At u y) (ex : ∀ᶠ x in 𝓝 y, Nonempty (Form u x)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝 y, ∀ D' : Sheets E, D'.At u x → ∃ g : Fin D'.k → Fin D.k,
      (∀ l, D.m l = ∑ l' ∈ univ.filter fun l' => g l' = l, D'.m l') ∧
      (∀ᶠ z in 𝓝 x, ∀ l, fderiv ℝ (D.Q l) z = ∑ l' ∈ univ.filter fun l' => g l' = l, fderiv ℝ (D'.Q l') z) ∧
        ∀ l', ‖D'.wt l' x-D.wt (g l') x‖ ≤ ε := by
  classical
  obtain ⟨F,f,O⟩ := h
  obtain ⟨γ,γ0,hγ⟩ : ∃ γ > 0, ∀ l l', l ≠ l' → γ ≤ ‖D.wt l y-D.wt l' y‖ := by
    have : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ l l', l ≠ l' → γ ≤ ‖D.wt l y-D.wt l' y‖ := by
      refine eventually_all.mpr fun l => eventually_all.mpr fun l' => ?_
      by_cases e : l = l'
      · exact Eventually.of_forall fun _ h => (h e).elim
      · have : 0 < ‖D.wt l y-D.wt l' y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun q => e (O.inj q))
        exact ((eventually_le_nhds this).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    obtain ⟨γ,h,h'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨γ,h',h⟩
  let ε₁ := min (ε/5) (γ/10)
  have ε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have e₁ : 5*ε₁ ≤ ε := by have := min_le_left (ε/5) (γ/10); simp only [ε₁]; linarith
  have e₂ : 10*ε₁ ≤ γ := by have := min_le_right (ε/5) (γ/10); simp only [ε₁]; linarith
  have close : ∀ {y : E} {D : Sheets E} {F : Form u y} {f : F.ι → Fin D.k}, D.Of F f →
      ∀ᶠ x in 𝓝 y, ∀ a, F.κ a ≠ 0 → ‖F.wt a x-D.wt (f a) y‖ ≤ ε₁ := fun {y D F f} O => by
    refine eventually_all.mpr fun a => ?_
    by_cases z : F.κ a = 0
    · exact Eventually.of_forall fun _ h => (h z).elim
    · filter_upwards [Metric.tendsto_nhds.mp (F.wt_cont a) ε₁ ε₁0] with x hx _
      rw [O.same a z,dist_eq_norm] at hx; exact hx.le
  have wc : ∀ᶠ x in 𝓝 y, ∀ l, ‖D.wt l x-D.wt l y‖ ≤ ε₁ := eventually_all.mpr fun l => by
    have c : ContinuousAt (fderiv ℝ (D.Q l)) y := ((O.smooth l).fderiv_right (m := 0) (by simp)).continuousAt
    have c' : ContinuousAt (D.wt l) y := c.const_smul (D.m l : ℝ)⁻¹
    filter_upwards [Metric.tendsto_nhds.mp c' ε₁ ε₁0] with x hx
    rw [dist_eq_norm] at hx; exact hx.le
  filter_upwards [(F.compare ε₁0).eventually_nhds,(close O).eventually_nhds,wc,ex.eventually_nhds,O.fderiv.eventually_nhds]
    with x h₁ h₂ h₃ h₄ h₅ D' ⟨F',f',O'⟩
  -- the values of the two families of sheets are close along the common refinement
  have key : ∀ᶠ z in 𝓝 x, ∃ (G : Form u z) (π : (Σ a, Fin (G.κ a)) ≃ Σ a, Fin (F.κ a)) (π' : (Σ a, Fin (G.κ a)) ≃ Σ a, Fin (F'.κ a)),
      (∀ a, ∑ j, G.wt (π.symm ⟨a,j⟩).1 z = fderiv ℝ (F.S a) z) ∧ (∀ a, ∑ j, G.wt (π'.symm ⟨a,j⟩).1 z = fderiv ℝ (F'.S a) z) ∧
        ∀ i, ‖D'.wt (f' (π' i).1) x-D.wt (f (π i).1) y‖ ≤ 4*ε₁ := by
    filter_upwards [h₁,h₂,h₄,F'.compare ε₁0,close O'] with z k₁ k₂ ⟨G⟩ k₃ k₄
    obtain ⟨π,p,q⟩ := k₁ G
    obtain ⟨π',p',q'⟩ := k₃ G
    refine ⟨G,π,π',p,p',fun i => ?_⟩
    have nz : ∀ {I : Type} {κ : I → ℕ} (i : Σ a, Fin (κ a)), κ i.1 ≠ 0 := fun i h => absurd i.2.2 (not_lt.mpr (h.le.trans (Nat.zero_le _)))
    have a := q i
    have b := q' i
    have c := k₂ _ (nz (π i))
    have d := k₄ _ (nz (π' i))
    rw [norm_sub_rev] at b d
    have e : D'.wt (f' (π' i).1) x-D.wt (f (π i).1) y = (D'.wt (f' (π' i).1) x-F'.wt (π' i).1 z)+(F'.wt (π' i).1 z-G.wt i.1 z)+
        (G.wt i.1 z-F.wt (π i).1 z)+(F.wt (π i).1 z-D.wt (f (π i).1) y) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_add₃_le (a := D'.wt (f' (π' i).1) x-F'.wt (π' i).1 z) (b := F'.wt (π' i).1 z-G.wt i.1 z) (c := G.wt i.1 z-F.wt (π i).1 z)
    linarith
  have hg : ∀ l', ∃ l, ‖D'.wt l' x-D.wt l y‖ ≤ 4*ε₁ := fun l' => by
    obtain ⟨G,π,π',-,-,q⟩ := key.self_of_nhds
    have := O'.pos l'
    rw [O'.mult] at this
    obtain ⟨a,ha,pa⟩ := exists_ne_zero_of_sum_ne_zero this.ne'
    refine ⟨f (π (π'.symm ⟨a,⟨0,Nat.pos_of_ne_zero pa⟩⟩)).1,?_⟩
    have := q (π'.symm ⟨a,⟨0,Nat.pos_of_ne_zero pa⟩⟩)
    rw [Equiv.apply_symm_apply] at this
    rwa [(mem_filter.mp ha).2] at this
  choose g hg using hg
  have uniq : ∀ l' l, ‖D'.wt l' x-D.wt l y‖ ≤ 4*ε₁ → l = g l' := fun l' l h => by
    by_contra c
    have a := hγ _ _ c
    have b := hg l'
    rw [norm_sub_rev] at h
    have := norm_add_le (D.wt l y-D'.wt l' x) (D'.wt l' x-D.wt (g l') y)
    rw [sub_add_sub_cancel] at this
    linarith
  have fib : ∀ {M : Type} [AddCommMonoid M] (P : F'.ι → M) (Q : Fin D'.k → M),
      (∀ l', Q l' = ∑ a ∈ univ.filter fun a => f' a = l', P a) → ∀ l,
        ∑ a ∈ univ.filter fun a => g (f' a) = l, P a = ∑ l' ∈ univ.filter fun l' => g l' = l, Q l' := by
    intro M _ P Q h l
    simp only [h]
    rw [sum_filter,sum_filter]
    have : ∀ l', (if g l' = l then ∑ a ∈ univ.filter fun a => f' a = l', P a else 0) =
        ∑ a, if f' a = l' then (if g (f' a) = l then P a else 0) else 0 := fun l' => by
      split_ifs with c
      · rw [sum_filter]
        refine sum_congr rfl fun a _ => ?_
        split_ifs with d e
        · rfl
        · exact (e (by rw [d]; exact c)).elim
        · rfl
      · refine (sum_eq_zero fun a _ => ?_).symm
        split_ifs with d e
        · exact (c (by rw [← d]; exact e)).elim
        · rfl
        · rfl
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq]; simp
  refine ⟨g,fun l => ?_,?_,fun l' => ?_⟩
  · obtain ⟨G,π,π',-,-,q⟩ := key.self_of_nhds
    have a := regroup π (fun _ => 1) (P := F.κ) (fun a => by simp) f l
    have b := regroup π' (fun _ => 1) (P := F'.κ) (fun a => by simp) (fun a => g (f' a)) l
    rw [O.mult,← a,← fib F'.κ D'.m O'.mult,← b]
    refine sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [uniq _ _ (q i)]
  · filter_upwards [key,h₅,O'.fderiv] with z ⟨G,π,π',p,p',q⟩ k k' l
    have a := regroup π (fun i => G.wt i.1 z) p f l
    have b := regroup π' (fun i => G.wt i.1 z) p' (fun a => g (f' a)) l
    rw [k,← a,← fib (fun a => fderiv ℝ (F'.S a) z) (fun l' => fderiv ℝ (D'.Q l') z) k',← b]
    refine sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    rw [uniq _ _ (q i)]
  · have a := hg l'
    have b := h₃ (g l')
    rw [norm_sub_rev] at b
    have := norm_add_le (D'.wt l' x-D.wt (g l') y) (D.wt (g l') y-D.wt (g l') x)
    rw [sub_add_sub_cancel] at this
    linarith

end HarmonicMaps
