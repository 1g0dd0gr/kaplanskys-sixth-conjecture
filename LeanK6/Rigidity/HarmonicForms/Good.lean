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

public import LeanK6.Rigidity.HarmonicForms.Coef
public import LeanK6.Rigidity.HarmonicForms.HomMetric

@[expose] public section

set_option autoImplicit false

/-! §4.1. Representations with a form of type (1,0) which are iterated
extensions of representations with harmonic metrics, split by flat families.
The maps between two of them have the two properties of a system of
coefficients. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module _root_.Metric Set
open scoped RealInnerProductSpace ContDiff

attribute [local instance] InnerProductSpace.complexToReal

section Local
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {H H' : Type} [NormedAddCommGroup H]
  [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H']

theorem comp_deriv (T : H →L[ℝ] H') {ζ : W → W →L[ℝ] H} {x : W} (h : DifferentiableAt ℝ ζ x) (v w : W) :
    fderiv ℝ (fun y => T.comp (ζ y)) x v w = T (fderiv ℝ ζ x v w) :=
  congrArg (fun L : W →L[ℝ] W →L[ℝ] H' => L v w)
    ((ContinuousLinearMap.compL ℝ W H H' T).hasFDerivAt.comp x h.hasFDerivAt).fderiv

theorem comp_diff (T : H →L[ℝ] H') {ζ : W → W →L[ℝ] H} {x : W} (h : DifferentiableAt ℝ ζ x) :
    DifferentiableAt ℝ (fun y => T.comp (ζ y)) x :=
  ((ContinuousLinearMap.compL ℝ W H H' T).hasFDerivAt.comp x h.hasFDerivAt).differentiableAt
end Local

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

namespace Coef

/-- The two properties pass along an isomorphism. -/
theorem Nice.iso {C C' : K.Coef} (T : C.H ≃L[ℝ] C'.H) (hσ : ∀ g u, T (C.σ g u) = C'.σ g (T u))
    (hj : ∀ u, T (C.j u) = C'.j (T u))
    (hθ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v u, T (C.θ p x v u) = C'.θ p x v (T u))
    (h : C'.Nice) : C.Nice := by
  let T₀ : C.H →L[ℝ] C'.H := T.toContinuousLinearMap
  have inj : Function.Injective T₀ := T.injective
  have ap : ∀ p {ζ : K.E → K.E →L[ℝ] C.H}, ContDiffOn ℝ ∞ ζ (ball 0 (K.r p)) →
      ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
        C'.d₁ (fun y => T₀.comp (ζ y)) p x v w = T₀ (C.d₁ ζ p x v w) := fun p ζ sζ x hx v w =>
    dol₁_map T₀ hj (hθ p x hx) isOpen_ball hx sζ v w
  refine ⟨fun τ sτ eτ e p x hx v => ?_,fun ζ e => ?_⟩
  · have s' : K.Smooth fun p => T₀ (τ p) := sτ.map T₀
    have := h.l0 (fun p => T₀ (τ p)) s' (fun g p => by rw [eτ]; exact hσ g _) (fun p x hx v w => by
      refine (dol₁_congr isOpen_ball (fun y hy => slope_map T₀ sτ p hy) hx v w).trans ?_
      exact (ap p (slope_smooth sτ p) x hx v w).trans (by rw [e p x hx,map_zero])) p x hx v
    refine inj ?_
    rw [map_zero,← this]
    exact (dol₀_map T₀ hj (hθ p x hx) isOpen_ball hx (sτ p) v).symm
  · let ζ' : K.Field fun g => C'.σ g := {
      val := fun p x => T₀.comp (ζ.val p x)
      smooth := fun p => contDiffOn_const.clm_comp (ζ.smooth p)
      law := fun p q g y hy φ hφ hp e w => by
        change T₀ (ζ.val q y w) = C'.σ g (T₀ (ζ.val p (φ y) (fderiv ℝ φ y w)))
        rw [ζ.law p q g y hy φ hφ hp e]; exact hσ g _ }
    obtain ⟨v,sv,ev,b⟩ := h.l1 ζ' fun p x hx =>
      Shut.congr isOpen_ball (fun y hy a b => (ap p (ζ.smooth p) y hy a b).symm) hx
        (Shut.map T₀ (dol₁_diff isOpen_ball (C.smooth p) (ζ.smooth p) hx) (e p x hx))
    let T₁ : C'.H →L[ℝ] C.H := T.symm.toContinuousLinearMap
    have s₁ : K.Smooth fun p => T₁ (v p) := sv.map T₁
    have back : ∀ u, T₀ (T₁ u) = u := T.apply_symm_apply
    refine ⟨fun p => T₁ (v p),s₁,fun g p => inj ?_,fun p x hx a c => inj ?_⟩
    · rw [back,ev]
      change _ = T (C.σ g (T₁ (v p)))
      rw [hσ]
      exact congrArg _ (back _).symm
    · rw [map_zero,← b p x hx a c,← ap p ((ζ.smooth p).sub (slope_smooth s₁ p)) x hx]
      refine dol₁_congr isOpen_ball (fun y hy => ?_) hx a c
      rw [ContinuousLinearMap.comp_sub,← slope_map T₀ s₁ p hy]
      simp only [back]
      rfl
end Coef

section Metric
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E} {P : Pair Γ J} (M : K.Metric P)

/-- The connection of a harmonic metric kills invariant vectors. -/
theorem Metric.fixed_at (hM : M.Flat) {a : E} (ha : ∀ g, P.ρ g a = a) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (w : K.E) : M.conn.val p x w a = 0 := by
  have h0 := centre_mem (K := K) (K.c p x)
  obtain ⟨φ,N,oN,xN,-,φx,sφ,-,eq,-⟩ := K.change (K.c p x) p 1 0 h0 x hx (by
    rw [K.centre,one_smul])
  rw [M.conn.law (K.c p x) p 1 x hx φ
    (by filter_upwards [oN.mem_nhds xN] with z hz using sφ.contDiffAt (oN.mem_nhds hz))
    (by rw [φx]; exact h0) (by filter_upwards [oN.mem_nhds xN] with z hz using eq z hz),φx]
  change P.ρ 1 (M.conn.val (K.c p x) 0 (fderiv ℝ φ x w) (P.ρ 1⁻¹ a)) = 0
  rw [ha,M.fixed hM ha,map_zero]

variable {j : E →L[ℝ] E}

/-- The system of coefficients of a harmonic metric. -/
def Metric.system (hM : M.Flat) (j : E →L[ℝ] E) : K.Coef where
  H := E
  σ := P.ρ
  j := j
  θ p := bar j (M.conn.val p)
  smooth p := bar_smooth (M.conn.smooth p)
  closed p _ hx v w := M.bar_closed hM p hx v w

/-- An equivariant function whose derivative has part of type (1,0) without curl is constant. -/
theorem Metric.still [Nonempty X] (hM : M.Flat) (jj : ∀ a, j (j a) = -a)
    (jQ : ∀ p x u a, j (M.conn.val p x u a) = M.conn.val p x u (j a)) {τ : X → E} (sτ : K.Smooth τ)
    (eτ : ∀ g p, τ (g • p) = P.ρ g (τ p))
    (h : ∀ p v w, dol₁ j (bar j (M.conn.val p)) (K.slope τ p) 0 v w = 0) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) :
    dol₀ j (bar j (M.conn.val p)) (fun y => τ (K.c p y)) x v = 0 := by
  have b : ∀ p, M.box τ p = 0 := fun p => by
    rw [← M.rest_d hM jQ (Affine.of_equiv sτ eτ) p,Metric.rest]
    have z : ∀ k, tor j (M.conn.val p) ((Affine.of_equiv sτ eτ).d.val p) 0 (bas K.E k)
        (turn K.E (bas K.E k)) = 0 := fun k => by
      rw [tor_dol jj]
      have := h p (bas K.E k) (turn K.E (bas K.E k))
      change (2 : ℝ) • j (dol₁ j (bar j (M.conn.val p)) (K.slope τ p) 0 _ _) = 0
      rw [this,map_zero,smul_zero]
    rw [Finset.sum_congr rfl fun k _ => z k,Finset.sum_const_zero,smul_zero]
  have c := fun p q => M.rigid sτ eτ b p q
  have inv : ∀ g, P.ρ g (τ (K.c p x)) = τ (K.c p x) := fun g => (eτ g _).symm.trans (c _ _)
  have d : fderiv ℝ (fun y => τ (K.c p y)) x = 0 := by
    have : (fun y => τ (K.c p y)) = fun _ => τ p := funext fun y => c _ _
    rw [this,fderiv_const_apply]
  rw [dol₀,d,bar_apply,M.fixed_at hM inv p hx]
  simp

theorem Metric.system_nice [Nonempty X] (hM : M.Flat) (jj : ∀ a, j (j a) = -a)
    (jQ : ∀ p x u a, j (M.conn.val p x u a) = M.conn.val p x u (j a))
    (jρ : ∀ g a, j (P.ρ g a) = P.ρ g (j a)) : (M.system hM j).Nice :=
  ⟨fun _ sτ eτ h p _ hx v => M.still hM jj jQ sτ eτ (fun p v w => h p 0 (centre_mem p) v w) p hx v,
    fun ζ h => M.exists_correct hM jj jQ jρ ζ h⟩
end Metric
end ClosedHermitianForm

section Bilinear
variable {a b c d : ℕ}

/-- The space of maps between the standard spaces as a real normed space. -/
def Ho (a b : ℕ) : Type := Hm a b

instance : NormedAddCommGroup (Ho a b) := inferInstanceAs (NormedAddCommGroup (Hm a b))
instance : NormedSpace ℂ (Ho a b) := inferInstanceAs (NormedSpace ℂ (Hm a b))
instance : NormedSpace ℝ (Ho a b) := inferInstanceAs (NormedSpace ℝ (Hm a b))
instance : IsScalarTower ℝ ℂ (Ho a b) := inferInstanceAs (IsScalarTower ℝ ℂ (Hm a b))
instance : FiniteDimensional ℂ (Ho a b) := inferInstanceAs (FiniteDimensional ℂ (Hm a b))
instance : FiniteDimensional ℝ (Ho a b) := FiniteDimensional.complexToReal (Ho a b)

/-- A map as an element of the space of maps. -/
def Ho.of (A : Hm a b) : Ho a b := A

/-- The map given by an element of the space of maps. -/
def Ho.fn (A : Ho a b) : Hm a b := A

theorem Ho.ext {A B : Ho a b} (h : ∀ v, A.fn v = B.fn v) : A = B := ContinuousLinearMap.ext h

/-- The product of maps, as a real bilinear map. -/
def mulL (a b c : ℕ) : Ho b c →L[ℝ] Ho a b →L[ℝ] Ho a c :=
  (ContinuousLinearMap.compL ℂ (Std a) (Std b) (Std c)).bilinearRestrictScalars ℝ ℝ

theorem mulL_fn (A : Ho b c) (B : Ho a b) (v : Std a) : (mulL a b c A B).fn v = A.fn (B.fn v) := rfl

theorem mulL_assoc (A : Ho c d) (B : Ho b c) (C : Ho a b) :
    mulL a b d (mulL b c d A B) C = mulL a c d A (mulL a b c B C) := rfl

theorem mulL_smul (z : ℂ) (A : Ho b c) (B : Ho a b) : mulL a b c A (z • B) = z • mulL a b c A B :=
  Ho.ext fun v => map_smul A.fn z (B.fn v)

theorem smul_mulL (z : ℂ) (A : Ho b c) (B : Ho a b) : mulL a b c (z • A) B = z • mulL a b c A B := rfl

/-- The identity. -/
def Ho.one (a : ℕ) : Ho a a := ContinuousLinearMap.id ℂ (Std a)

theorem one_mulL (A : Ho a b) : mulL a b b (Ho.one b) A = A := rfl
theorem mulL_one (A : Ho a b) : mulL a a b A (Ho.one a) = A := rfl

/-- The multiplication by a number. -/
def scaleL (ε : ℂ) (a b : ℕ) : Ho a b →L[ℝ] Ho a b :=
  (ε • ContinuousLinearMap.id ℂ (Ho a b)).restrictScalars ℝ

theorem scaleL_apply (ε : ℂ) (A : Ho a b) : scaleL ε a b A = ε • A := rfl

variable {Γ : Type} [Group Γ]

/-- The operators of a representation. -/
def oph {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) : Ho n n := opr ρ g

theorem oph_fn {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) (v : Std n) : (oph ρ g).fn v = ρ g v :=
  rfl

theorem oph_mul {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g h : Γ) :
    oph ρ (g*h) = mulL n n n (oph ρ g) (oph ρ h) := opr_mul ρ g h

theorem oph_one {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) : oph ρ 1 = Ho.one n := opr_one ρ

theorem oph_inv {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) :
    mulL n n n (oph ρ g⁻¹) (oph ρ g) = Ho.one n := by rw [← oph_mul,inv_mul_cancel,oph_one]

theorem oph_inv' {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) (g : Γ) :
    mulL n n n (oph ρ g) (oph ρ g⁻¹) = Ho.one n := by rw [← oph_mul,mul_inv_cancel,oph_one]

/-- The real operators of the representation on the maps. -/
def homAct (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) :
    Γ →* (Ho a b →L[ℝ] Ho a b) where
  toFun g := (mulL a b b (oph ρ₂ g)).comp ((mulL a a b).flip (oph ρ₁ g⁻¹))
  map_one' := ContinuousLinearMap.ext fun A => by
    change mulL a b b (oph ρ₂ 1) (mulL a a b A (oph ρ₁ 1⁻¹)) = A
    rw [inv_one,oph_one,oph_one,one_mulL,mulL_one]
  map_mul' g h := ContinuousLinearMap.ext fun A => by
    change mulL a b b (oph ρ₂ (g*h)) (mulL a a b A (oph ρ₁ (g*h)⁻¹)) =
      mulL a b b (oph ρ₂ g) (mulL a a b (mulL a b b (oph ρ₂ h) (mulL a a b A (oph ρ₁ h⁻¹)))
        (oph ρ₁ g⁻¹))
    rw [mul_inv_rev,oph_mul,oph_mul]
    simp only [mulL_assoc]

theorem homAct_apply (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b)) (g : Γ)
    (A : Ho a b) : homAct ρ₁ ρ₂ g A = mulL a b b (oph ρ₂ g) (mulL a a b A (oph ρ₁ g⁻¹)) := rfl

theorem homAct_comp (ρ₁ : Γ →* Module.End ℂ (Std a)) (ρ₂ : Γ →* Module.End ℂ (Std b))
    (ρ₃ : Γ →* Module.End ℂ (Std c)) (g : Γ) (A : Ho b c) (B : Ho a b) :
    homAct ρ₁ ρ₃ g (mulL a b c A B) = mulL a b c (homAct ρ₂ ρ₃ g A) (homAct ρ₁ ρ₂ g B) := by
  have e : mulL b b b (oph ρ₂ g⁻¹) (mulL b b b (oph ρ₂ g) (Ho.one b)) = Ho.one b := by
    rw [mulL_one,oph_inv]
  rw [homAct_apply,homAct_apply,homAct_apply]
  simp only [mulL_assoc]
  rw [← mulL_assoc (oph ρ₂ g⁻¹) (oph ρ₂ g),oph_inv,one_mulL]
end Bilinear

namespace ClosedHermitianForm
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {K : ClosedHermitianForm Γ X}

/-- A closed equivariant one-form with values in the operators of a representation. -/
structure Loc (K : ClosedHermitianForm Γ X) {n : ℕ} (ρ : Γ →* Module.End ℂ (Std n)) where
  form : K.Field fun g => homAct ρ ρ g
  closed : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v w,
    fderiv ℝ (form.val p) x v w = fderiv ℝ (form.val p) x w v

section Pairs
variable {a b c d : ℕ} {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ₂ : Γ →* Module.End ℂ (Std b)}
  {ρ₃ : Γ →* Module.End ℂ (Std c)} {ρ₄ : Γ →* Module.End ℂ (Std d)} {ε : ℂ}

/-- The system of coefficients of the maps between two representations. -/
def Loc.hom (ε : ℂ) (V₁ : K.Loc ρ₁) (V₂ : K.Loc ρ₂) : K.Coef where
  H := Ho a b
  σ := homAct ρ₁ ρ₂
  j := scaleL ε a b
  θ p x := (mulL a b b).comp (V₂.form.val p x)-(mulL a a b).flip.comp (V₁.form.val p x)
  smooth p := (contDiffOn_const.clm_comp (V₂.form.smooth p)).sub
    (contDiffOn_const.clm_comp (V₁.form.smooth p))
  closed p x hx v w := by
    have d₁ := V₁.form.diff p hx
    have d₂ := V₂.form.diff p hx
    rw [fderiv_fun_sub (comp_diff _ d₂) (comp_diff _ d₁)]
    simp only [sub_apply]
    rw [comp_deriv _ d₂,comp_deriv _ d₁,comp_deriv _ d₂,comp_deriv _ d₁,V₁.closed p x hx v w,
      V₂.closed p x hx v w]

/-- A flat equivariant family of maps. -/
structure Arrow (ε : ℂ) (V₁ : K.Loc ρ₁) (V₂ : K.Loc ρ₂) where
  t : X → Ho a b
  smooth : K.Smooth t
  equiv : ∀ g p, t (g • p) = homAct ρ₁ ρ₂ g (t p)
  flat : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, (1/2 : ℝ) • (K.slope t p x v-
    ε • K.slope t p x (turn K.E v))+(mulL a b b (V₂.form.val p x v) (t (K.c p x))-
      mulL a a b (t (K.c p x)) (V₁.form.val p x v)) = 0

/-- Composition with a flat family on the left. -/
def Arrow.post {V₂ : K.Loc ρ₂} {V₃ : K.Loc ρ₃} (t : Arrow ε V₂ V₃) (V₁ : K.Loc ρ₁) :
    Coef.Op (V₁.hom ε V₂) (V₁.hom ε V₃) where
  f p := mulL a b c (t.t p)
  smooth p := (mulL a b c).contDiff.comp_contDiffOn (t.smooth p)
  move := fun g p (u : Ho a b) => by
    change mulL a b c (t.t (g • p)) (homAct ρ₁ ρ₂ g u) = homAct ρ₁ ρ₃ g (mulL a b c (t.t p) u)
    rw [t.equiv,homAct_comp ρ₁ ρ₂ ρ₃]
  lin p u := mulL_smul ε (t.t p) u
  flat := fun p x hx v (u : Ho a b) => by
    have s : ∀ v, K.slope (fun p => mulL a b c (t.t p)) p x v = mulL a b c (K.slope t.t p x v) :=
      fun v => congrArg (fun L : K.E →L[ℝ] _ => L v) (slope_map (mulL a b c) t.smooth p hx)
    have f := congrArg (fun A : Ho b c => mulL a b c A u) (t.flat p x hx v)
    change (1/2 : ℝ) • (K.slope (fun p => mulL a b c (t.t p)) p x v u-
      ε • K.slope (fun p => mulL a b c (t.t p)) p x (turn K.E v) u)+
        (mulL a c c (V₃.form.val p x v) (mulL a b c (t.t (K.c p x)) u)-
          mulL a a c (mulL a b c (t.t (K.c p x)) u) (V₁.form.val p x v)) =
      mulL a b c (t.t (K.c p x)) (mulL a b b (V₂.form.val p x v) u-
        mulL a a b u (V₁.form.val p x v))
    rw [s,s]
    simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_mulL,map_zero,
      zero_apply,mulL_assoc] at f ⊢
    rw [← sub_eq_zero,← f]; abel

/-- Composition with a flat family on the right. -/
def Arrow.pre {V₁ : K.Loc ρ₁} {V₂ : K.Loc ρ₂} (t : Arrow ε V₁ V₂) (V₃ : K.Loc ρ₃) :
    Coef.Op (V₂.hom ε V₃) (V₁.hom ε V₃) where
  f p := (mulL a b c).flip (t.t p)
  smooth p := (mulL a b c).flip.contDiff.comp_contDiffOn (t.smooth p)
  move := fun g p (u : Ho b c) => by
    change mulL a b c (homAct ρ₂ ρ₃ g u) (t.t (g • p)) = homAct ρ₁ ρ₃ g (mulL a b c u (t.t p))
    rw [t.equiv,homAct_comp ρ₁ ρ₂ ρ₃]
  lin p u := smul_mulL ε u (t.t p)
  flat := fun p x hx v (u : Ho b c) => by
    have s : ∀ v, K.slope (fun p => (mulL a b c).flip (t.t p)) p x v =
        (mulL a b c).flip (K.slope t.t p x v) := fun v =>
      congrArg (fun L : K.E →L[ℝ] _ => L v) (slope_map (mulL a b c).flip t.smooth p hx)
    have f := congrArg (fun A : Ho a b => mulL a b c u A) (t.flat p x hx v)
    change (1/2 : ℝ) • (K.slope (fun p => (mulL a b c).flip (t.t p)) p x v u-
      ε • K.slope (fun p => (mulL a b c).flip (t.t p)) p x (turn K.E v) u)+
        (mulL a c c (V₃.form.val p x v) (mulL a b c u (t.t (K.c p x)))-
          mulL a a c (mulL a b c u (t.t (K.c p x))) (V₁.form.val p x v)) =
      mulL a b c (mulL b c c (V₃.form.val p x v) u-mulL b b c u (V₂.form.val p x v)) (t.t (K.c p x))
    rw [s,s]
    simp only [map_add,map_sub,map_smul,sub_apply,mulL_smul,map_zero,mulL_assoc,
      ContinuousLinearMap.flip_apply] at f ⊢
    rw [← sub_eq_zero,← f]; abel

variable (K) in
/-- Iterated extensions of representations with harmonic metrics. -/
inductive Good (ε : ℂ) : ∀ {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)}, K.Loc ρ → Prop
  | flat {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)} (V : K.Loc ρ) (M : K.Metric (cpx ρ)) (hM : M.Flat)
      (h : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V.form.val p x v =
        (-(ε/2)) • Ho.of (cl (M.conn.val p x (turn K.E v)))) : Good ε V
  | ext {a n b : ℕ} {ρ₁ : Γ →* Module.End ℂ (Std a)} {ρ : Γ →* Module.End ℂ (Std n)}
      {ρ₂ : Γ →* Module.End ℂ (Std b)} (V₁ : K.Loc ρ₁) (V : K.Loc ρ) (V₂ : K.Loc ρ₂)
      (i : Arrow ε V₁ V) (q : Arrow ε V V₂) (s : Arrow ε V₂ V) (r : Arrow ε V V₁)
      (i₀ : Ho a n) (hi : ∀ p, i.t p = i₀) (q₀ : Ho n b) (hq : ∀ p, q.t p = q₀)
      (ri : ∀ p, mulL a n a (r.t p) i₀ = Ho.one a) (qs : ∀ p, mulL b n b q₀ (s.t p) = Ho.one b)
      (sum : ∀ p, mulL n a n i₀ (r.t p)+mulL n b n (s.t p) q₀ = Ho.one n) :
      Good ε V₁ → Good ε V₂ → Good ε V

section Flat
variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  {P : Pair Γ (turnL D)}

/-- The connection of a metric on a complex space is complex linear. -/
theorem Metric.conn_smul (M : K.Metric P) (p : X) (x v : K.E) (z : ℂ) (u : D) :
    M.conn.val p x v (z • u) = z • M.conn.val p x v u := by
  have e : ∀ u : D, z • u = z.re • u+z.im • turnL D u := fun u => by
    change _ = z.re • u+z.im • Complex.I • u
    rw [← Complex.coe_smul z.re,← Complex.coe_smul z.im,smul_smul,← add_smul,Complex.re_add_im]
  rw [e,e,map_add,map_smul,map_smul,M.conn_comm]

theorem Metric.conn_cl (M : K.Metric P) (p : X) (x v : K.E) (u : D) :
    cl (M.conn.val p x v) u = M.conn.val p x v u := cl_of (M.conn_comm p x v) u
end Flat

/-- The space of maps is the space of columns. -/
def tabh (a b : ℕ) : Ho a b ≃L[ℝ] Hs a b := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun A => tab A.fn
    map_add' := fun A B => map_add tab A.fn B.fn
    map_smul' := fun r A => by
      rw [RingHom.id_apply,← Complex.coe_smul r (tab _),← map_smul tab]; rfl
    invFun := fun x => Ho.of (tab.symm x)
    left_inv := fun A => tab.symm_apply_apply A
    right_inv := fun x => tab.apply_symm_apply x }

theorem tabh_apply (A : Ho a b) : tabh a b A = tab A.fn := rfl

/-- The multiplication by a number on the columns. -/
def scaleT (ε : ℂ) (a b : ℕ) : Hs a b →L[ℝ] Hs a b :=
  (ε • ContinuousLinearMap.id ℂ (Hs a b)).restrictScalars ℝ

theorem scaleT_apply (ε : ℂ) (u : Hs a b) : scaleT ε a b u = ε • u := rfl

/-- The operators of the maps between two representations with harmonic metrics are
those of the metric on the maps. -/
theorem flat_θ {V₁ : K.Loc ρ₁} {V₂ : K.Loc ρ₂} (M₁ : K.Metric (cpx ρ₁)) (M₂ : K.Metric (cpx ρ₂))
    (f₁ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V₁.form.val p x v =
      (-(ε/2)) • Ho.of (cl (M₁.conn.val p x (turn K.E v))))
    (f₂ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V₂.form.val p x v =
      (-(ε/2)) • Ho.of (cl (M₂.conn.val p x (turn K.E v)))) (p : X) {x : K.E}
    (hx : x ∈ ball (0 : K.E) (K.r p)) (v : K.E) (u : Ho a b) :
    tabh a b (mulL a b b (V₂.form.val p x v) u-mulL a a b u (V₁.form.val p x v)) =
      bar (scaleT ε a b) ((homMetric M₁ M₂).conn.val p) x v (tabh a b u) := by
  change tab (Ho.fn (mulL a b b (V₂.form.val p x v) u-mulL a a b u (V₁.form.val p x v))) =
    bar (scaleT ε a b) ((homMetric M₁ M₂).conn.val p) x v (tab (Ho.fn u))
  rw [bar_apply,homMetric_conn M₁ M₂ p hx,f₁ p x hx,f₂ p x hx,sub_apply,post_tab,pre_tab,
    scaleT_apply,← map_sub,← map_smul,← Complex.coe_smul,← map_smul]
  refine congrArg tab (ContinuousLinearMap.ext fun w => ?_)
  set A := cl (M₁.conn.val p x (turn K.E v))
  set B := cl (M₂.conn.val p x (turn K.E v))
  change (-(ε/2)) • B (Ho.fn u w)-Ho.fn u ((-(ε/2)) • A w) =
    ((-(1/2 : ℝ) : ℝ) : ℂ) • ε • (B (Ho.fn u w)-Ho.fn u (A w))
  rw [map_smul,smul_smul,← smul_sub]
  congr 1
  push_cast; ring

/-- The representation on the columns. -/
theorem tabh_act (g : Γ) (u : Ho a b) :
    tabh a b (homAct ρ₁ ρ₂ g u) = (homPair ρ₁ ρ₂).ρ g (tabh a b u) := (homPair_tab ρ₁ ρ₂ g u).symm

theorem scaleT_twice (hε : ε*ε = -1) (u : Hs a b) : scaleT ε a b (scaleT ε a b u) = -u := by
  rw [scaleT_apply,scaleT_apply,smul_smul,hε,neg_one_smul]

theorem scaleT_act (g : Γ) (u : Hs a b) :
    scaleT ε a b ((homPair ρ₁ ρ₂).ρ g u) = (homPair ρ₁ ρ₂).ρ g (scaleT ε a b u) :=
  (map_smul (moved (homRep ρ₁ ρ₂) tabₗ g) ε u).symm

/-- The maps between two representations with harmonic metrics. -/
theorem flat_nice [Nonempty X] (hε : ε*ε = -1) {V₁ : K.Loc ρ₁} {V₂ : K.Loc ρ₂}
    (M₁ : K.Metric (cpx ρ₁)) (h₁ : M₁.Flat) (M₂ : K.Metric (cpx ρ₂)) (h₂ : M₂.Flat)
    (f₁ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V₁.form.val p x v =
      (-(ε/2)) • Ho.of (cl (M₁.conn.val p x (turn K.E v))))
    (f₂ : ∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V₂.form.val p x v =
      (-(ε/2)) • Ho.of (cl (M₂.conn.val p x (turn K.E v)))) : (V₁.hom ε V₂).Nice := by
  have hM := homMetric_flat M₁ M₂ h₁ h₂
  refine Coef.Nice.iso (C' := (homMetric M₁ M₂).system hM (scaleT ε a b)) (tabh a b)
    (fun g (u : Ho a b) => tabh_act g u) (fun (u : Ho a b) => map_smul tab ε (Ho.fn u))
    (fun p x hx v (u : Ho a b) => flat_θ M₁ M₂ f₁ f₂ p hx v u) ((homMetric M₁ M₂).system_nice hM
      (scaleT_twice hε) (fun p x v u => ((homMetric M₁ M₂).conn_smul p x v ε u).symm) scaleT_act)

section Step
variable {n : ℕ} {ρ : Γ →* Module.End ℂ (Std n)} {V₁ : K.Loc ρ₁} {V : K.Loc ρ} {V₂ : K.Loc ρ₂}
  (i : Arrow ε V₁ V) (q : Arrow ε V V₂) (s : Arrow ε V₂ V) (r : Arrow ε V V₁)
  {i₀ : Ho a n} (hi : ∀ p, i.t p = i₀) {q₀ : Ho n b} (hq : ∀ p, q.t p = q₀)
  (ri : ∀ p, mulL a n a (r.t p) i₀ = Ho.one a) (qs : ∀ p, mulL b n b q₀ (s.t p) = Ho.one b)
  (sum : ∀ p, mulL n a n i₀ (r.t p)+mulL n b n (s.t p) q₀ = Ho.one n)
include i q s r hi hq ri qs sum

/-- The maps into an extension. -/
theorem nice_target [Nonempty X] (U : K.Loc ρ₃) (h₁ : (U.hom ε V₁).Nice) (h₂ : (U.hom ε V₂).Nice) :
    (U.hom ε V).Nice := by
  refine Coef.Nice.ext (i.post U) (q.post U) (s.post U) (r.post U) (I₀ := mulL c a n i₀)
    (fun p => congrArg (mulL c a n) (hi p)) (Q₀ := mulL c n b q₀)
    (fun p => congrArg (mulL c n b) (hq p))
    (fun p (u : Ho c a) => ?_) (fun p (u : Ho c b) => ?_) (fun p (u : Ho c n) => ?_) h₁ h₂
  · change mulL c n a (r.t p) (mulL c a n i₀ u) = u
    rw [← mulL_assoc,ri,one_mulL]
  · change mulL c n b q₀ (mulL c b n (s.t p) u) = u
    rw [← mulL_assoc,qs,one_mulL]
  · change mulL c a n i₀ (mulL c n a (r.t p) u)+mulL c b n (s.t p) (mulL c n b q₀ u) = u
    rw [← mulL_assoc,← mulL_assoc,← add_apply,← map_add,sum,one_mulL]

/-- The maps from an extension. -/
theorem nice_source [Nonempty X] (U : K.Loc ρ₃) (h₁ : (V₁.hom ε U).Nice) (h₂ : (V₂.hom ε U).Nice) :
    (V.hom ε U).Nice := by
  refine Coef.Nice.ext (q.pre U) (i.pre U) (r.pre U) (s.pre U) (I₀ := (mulL n b c).flip q₀)
    (fun p => congrArg (mulL n b c).flip (hq p)) (Q₀ := (mulL a n c).flip i₀)
    (fun p => congrArg (mulL a n c).flip (hi p))
    (fun p (u : Ho b c) => ?_) (fun p (u : Ho a c) => ?_) (fun p (u : Ho n c) => ?_) h₂ h₁
  · change mulL b n c (mulL n b c u q₀) (s.t p) = u
    rw [mulL_assoc,qs,mulL_one]
  · change mulL a n c (mulL n a c u (r.t p)) i₀ = u
    rw [mulL_assoc,ri,mulL_one]
  · change mulL n b c (mulL b n c u (s.t p)) q₀+mulL n a c (mulL a n c u i₀) (r.t p) = u
    rw [mulL_assoc,mulL_assoc,← map_add,add_comm (mulL n b n (s.t p) q₀),sum,mulL_one]
end Step

/-- The maps between two iterated extensions have the two properties. -/
theorem Good.nice [Nonempty X] (hε : ε*ε = -1) {V₁ : K.Loc ρ₁} {V₂ : K.Loc ρ₂} (g₁ : Good K ε V₁)
    (g₂ : Good K ε V₂) : (V₁.hom ε V₂).Nice := by
  have first : ∀ {a : ℕ} {ρ₁ : Γ →* Module.End ℂ (Std a)} (V₁ : K.Loc ρ₁) (M₁ : K.Metric (cpx ρ₁)),
      M₁.Flat → (∀ p, ∀ x ∈ ball (0 : K.E) (K.r p), ∀ v, V₁.form.val p x v =
        (-(ε/2)) • Ho.of (cl (M₁.conn.val p x (turn K.E v)))) → (V₁.hom ε V₂).Nice := by
    intro a ρ₁ V₁ M₁ h₁ f₁
    induction g₂ with
    | flat V M hM h => exact flat_nice hε M₁ h₁ M hM f₁ h
    | ext V₁' V V₂' i q s r i₀ hi q₀ hq ri qs sum _ _ ih₁ ih₂ =>
      exact nice_target i q s r hi hq ri qs sum V₁ ih₁ ih₂
  induction g₁ with
  | flat V M hM h => exact first V M hM h
  | ext V₁' V V₂' i q s r i₀ hi q₀ hq ri qs sum _ _ ih₁ ih₂ =>
    exact nice_source i q s r hi hq ri qs sum V₂ ih₁ ih₂
end Pairs
end ClosedHermitianForm
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
