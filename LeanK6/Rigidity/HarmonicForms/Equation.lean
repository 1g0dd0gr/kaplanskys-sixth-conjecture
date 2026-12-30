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

public import LeanK6.Rigidity.HarmonicForms.Step
public import LeanK6.Rigidity.HarmonicForms.Tension

@[expose] public section

set_option autoImplicit false

/-! §4.1. The equation of the continuity method for harmonic metrics: the
tension is a multiple of the difference of two positive terms. It is a
semilinear equation for the operator of the manifold. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace LeanK6.PeriodMaps.Harmonic.Elliptic
open Topology Filter Module Metric Set
open scoped RealInnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E →L[ℝ] E}

open Form

namespace Net
variable {Γ X : Type} [Group Γ] [MulAction Γ X] {W : Type} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {N : Net Γ X W} {P : Pair Γ J}

variable (N P) in
/-- The two positive terms. -/
structure Force where
  A : N.sect P.flip.twist
  B : N.sect P.twist
  posA : ∀ p, A.1 p ∈ Pos J
  posB : ∀ p, B.1 p ∈ Pos J

namespace Force

/-- The terms for the inverse metric. -/
def flip (Q : N.Force P) : N.Force P.flip := ⟨Q.B,Q.A,Q.posB,Q.posA⟩

variable (Q : N.Force P)

/-- The equation in a chart. -/
def expr (i : N.ι) (z : ℝ × W × Form J × (W →L[ℝ] Form J)) : Form J :=
  N.κ i • ∑ j, blend (z.2.2.2 (N.a i z.2.1 (stdOrthonormalBasis ℝ W j))) (inv z.2.2.1)
    (z.2.2.2 (stdOrthonormalBasis ℝ W j))+
      z.1 • (sand z.2.2.1 (Q.A.1 (N.c i z.2.1))-Q.B.1 (N.c i z.2.1))

theorem expr_smooth (i : N.ι) :
    ContDiffOn ℝ ∞ (Q.expr i) (univ ×ˢ (ball 0 4 ×ˢ (Pos J ×ˢ univ))) := by
  set U : Set (ℝ × W × Form J × (W →L[ℝ] Form J)) := univ ×ˢ (ball 0 4 ×ˢ (Pos J ×ˢ univ))
  have t : ContDiffOn ℝ ∞ (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.1) U := contDiffOn_fst
  have x : ContDiffOn ℝ ∞ (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.2.1) U :=
    contDiff_snd.fst.contDiffOn
  have h : ContDiffOn ℝ ∞ (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.2.2.1) U :=
    contDiff_snd.snd.fst.contDiffOn
  have p : ContDiffOn ℝ ∞ (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.2.2.2) U :=
    contDiff_snd.snd.snd.contDiffOn
  have mx : MapsTo (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.2.1) U (ball 0 4) :=
    fun z hz => hz.2.1
  have mh : MapsTo (fun z : ℝ × W × Form J × (W →L[ℝ] Form J) => z.2.2.1) U (Pos J) :=
    fun z hz => hz.2.2.1
  have k := inv_smooth.comp h mh
  have a := (N.smooth i).comp x mx
  have A := (Q.A.2.1 i).comp x mx
  have B := (Q.B.2.1 i).comp x mx
  refine ((ContDiffOn.sum fun j _ => blend_smooth (p.clm_apply (a.clm_apply contDiffOn_const)) k
    (p.clm_apply contDiffOn_const)).const_smul _).add (t.smul ((sand_smooth h A).sub B))

/-- The equation, for sections. -/
def value (t : ℝ) (H : N.sect P.twist) (hH : ∀ p, H.1 p ∈ Pos J) : N.sect P.twist :=
  (1/2 : ℝ) • (N.Lap _ H+sandS H (N.Lap _ (invS H hH)))+t • (sandS H Q.A-Q.B)

theorem value_chart (t : ℝ) {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (i : N.ι) {x : W}
    (hx : x ∈ ball (0 : W) 4) :
    (Q.value t H hH).1 (N.c i x) = Q.expr i (t,x,N.jet H.1 i x) := by
  refine ext_form fun v => ?_
  set b := stdOrthonormalBasis ℝ W
  set F := t • (sand (H.1 (N.c i x)) (Q.A.1 (N.c i x))-Q.B.1 (N.c i x))
  have l₁ : (N.Lap _ H).1 (N.c i x) = N.κ i • ∑ j, hess (inChart H i) x (N.a i x (b j)) (b j) :=
    lap_chart H.2 i hx
  have l₂ : (N.Lap _ (invS H hH)).1 (N.c i x) =
      N.κ i • ∑ j, hess (inChart (invS H hH) i) x (N.a i x (b j)) (b j) :=
    lap_chart (invS H hH).2 i hx
  change ⟪op ((1/2 : ℝ) • ((N.Lap _ H).1 (N.c i x)+
    sand (H.1 (N.c i x)) ((N.Lap _ (invS H hH)).1 (N.c i x)))+F) v,v⟫ =
      ⟪op (N.κ i • ∑ j, blend (fderiv ℝ (inChart H i) x (N.a i x (b j))) (inv (H.1 (N.c i x)))
        (fderiv ℝ (inChart H i) x (b j))+F) v,v⟫
  rw [op_add,op_add,inner_add_left,inner_add_left,op_smul,op_add,real_inner_smul_left,
    inner_add_left,sand_form,l₁,l₂,sum_form,sum_form,sum_form]
  congr 1
  simp only [blend_form]
  have each := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) =>
    inverse_pair (i := i) hH hx (N.a i x (b j)) (b j) v
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at each
  linear_combination (N.κ i/2)*each

open Classical in
/-- The equation as a semilinear expression. -/
def semi : N.Semi P.twist where
  O := Pos J
  isOpen := pos_open
  inv g _ hv := P.twist_pos g hv
  F := Q.expr
  smooth := Q.expr_smooth
  val t H := if hH : ∀ p, H.1 p ∈ Pos J then Q.value t H hH else 0
  chart t H hH i x hx := by
    rw [dite_eq_left hH]; exact Q.value_chart t hH i hx

theorem semi_val (t : ℝ) {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) :
    Q.semi.val t H = Q.value t H hH := dite_eq_left hH

/-- A solution of the equation. -/
structure Sol (t : ℝ) (H : N.sect P.twist) : Prop where
  pos : ∀ p, H.1 p ∈ Pos J
  eq : N.Lap _ H = Q.semi.val t H

variable {Q}

theorem sol_iff {t : ℝ} {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) :
    Q.Sol t H ↔ tension H hH = t • (sandS H Q.A-Q.B) := by
  have e : N.Lap _ H-Q.value t H hH = tension H hH-t • (sandS H Q.A-Q.B) := by
    simp only [value,tension]
    set a := N.Lap _ H
    set b := sandS H (N.Lap _ (invS H hH))
    have : a = (1/2 : ℝ) • (a+b)+(1/2 : ℝ) • (a-b) := by
      rw [← smul_add]
      have : a+b+(a-b) = (2 : ℝ) • a := by rw [two_smul]; abel
      rw [this,smul_smul]; norm_num
    nth_rewrite 1 [this]
    abel
  constructor
  · intro h
    have := h.eq
    rw [semi_val Q t hH,← sub_eq_zero,e,sub_eq_zero] at this
    exact this
  · intro h
    refine ⟨hH,?_⟩
    rw [semi_val Q t hH,← sub_eq_zero,e,sub_eq_zero]; exact h

/-- The inverse of a solution is a solution for the inverse terms. -/
theorem Sol.flip {t : ℝ} {H : N.sect P.twist} (h : Q.Sol t H) : Q.flip.Sol t (invS H h.pos) := by
  refine (sol_iff (invS_pos h.pos)).mpr ((tension_inv h.pos).trans
    (Subtype.ext (funext fun p => op_injective (ContinuousLinearMap.ext fun v => ?_))))
  have l := Pos.left (h.pos p)
  have r := Pos.right (h.pos p)
  set K := inv (H.1 p)
  have e : op ((tension H h.pos).1 p) (op K v) = t • (op (H.1 p) (op (Q.A.1 p)
      (op (H.1 p) (op K v)))-op (Q.B.1 p) (op K v)) :=
    congrArg (fun s : N.sect P.twist => op (s.1 p) (op K v)) ((sol_iff h.pos).mp h)
  change -op K (op ((tension H h.pos).1 p) (op K v)) =
    t • (op K (op (Q.B.1 p) (op K v))-op (Q.A.1 p) v)
  rw [e,r,map_smul,map_sub,l,← smul_neg,neg_sub]

/-- The operator applied to a solution, as a form. -/
theorem value_form (Q : N.Force P) (t : ℝ) {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J) (i : N.ι)
    {x : W} (hx : x ∈ ball (0 : W) 4) {κ : Type} [Fintype κ] {ξ : κ → W} (hξ : Frame (N.a i x) ξ)
    (v : E) : ⟪op ((Q.semi.val t H).1 (N.c i x)) v,v⟫ =
      N.κ i*∑ k, ⟪op (inv (H.1 (N.c i x))) (op (fderiv ℝ (inChart H i) x (ξ k)) v),
        op (fderiv ℝ (inChart H i) x (ξ k)) v⟫+
          t*(⟪op (Q.A.1 (N.c i x)) (op (H.1 (N.c i x)) v),op (H.1 (N.c i x)) v⟫-
            ⟪op (Q.B.1 (N.c i x)) v,v⟫) := by
  rw [semi_val Q t hH,value_chart Q t hH i hx]
  let ℓ : W →L[ℝ] E := (ContinuousLinearMap.apply ℝ E v).comp (op.comp (fderiv ℝ (inChart H i) x))
  let T : W →L[ℝ] W →L[ℝ] ℝ := (innerSL ℝ).bilinearComp ((op (inv (H.1 (N.c i x)))).comp ℓ) ℓ
  have tr := hξ.trace (stdOrthonormalBasis ℝ W) T
  change ⟪op (N.κ i • ∑ j, blend (fderiv ℝ (inChart H i) x (N.a i x (stdOrthonormalBasis ℝ W j)))
    (inv (H.1 (N.c i x))) (fderiv ℝ (inChart H i) x (stdOrthonormalBasis ℝ W j))+
      t • (sand (H.1 (N.c i x)) (Q.A.1 (N.c i x))-Q.B.1 (N.c i x))) v,v⟫ = _
  rw [op_add,inner_add_left,sum_form,op_smul,op_sub,real_inner_smul_left,inner_sub_left,sand_form]
  congr 2
  simp only [blend_form]
  exact tr.symm

/-- The linearization, as a form. -/
theorem lin_form (Q : N.Force P) (t : ℝ) {H : N.sect P.twist} (hH : ∀ p, H.1 p ∈ Pos J)
    (k : N.sect P.twist) (i : N.ι) {x : W} (hx : x ∈ ball (0 : W) 4) {κ : Type} [Fintype κ]
    {ξ : κ → W} (hξ : Frame (N.a i x) ξ) (v : E) {α : κ → E}
    (hα : ∀ j, op (H.1 (N.c i x)) (α j) = op (fderiv ℝ (inChart H i) x (ξ j)) v) :
    ⟪op ((Q.semi.lin t H k).1 (N.c i x)) v,v⟫ =
      N.κ i*∑ j, (2*⟪op (fderiv ℝ (inChart k i) x (ξ j)) v,α j⟫-⟪op (k.1 (N.c i x)) (α j),α j⟫)+
        t*(2*⟪op (Q.A.1 (N.c i x)) (op (H.1 (N.c i x)) v),op (k.1 (N.c i x)) v⟫) := by
  set h := H.1 (N.c i x) with hh
  set l := k.1 (N.c i x) with hl
  have ph : h ∈ Pos J := hH _
  let ℓ : Form J →L[ℝ] ℝ := ((innerSL ℝ).flip v).comp ((ContinuousLinearMap.apply ℝ E v).comp op)
  have D₁ : HasDerivAt (fun s : ℝ => ⟪op ((Q.semi.val t (H+s • k)).1 (N.c i x)) v,v⟫)
      ⟪op ((Q.semi.lin t H k).1 (N.c i x)) v,v⟫ 0 := by
    rw [Semi.lin_chart (S := Q.semi) t H hH k i x hx]
    exact ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Semi.along (S := Q.semi) t hH k i hx)
  have line : ∀ B C : Form J, Twice (fun s : ℝ => B+s • C) C 0 := fun B C => by
    have := (Twice.const B).add (Twice.id.map ((ContinuousLinearMap.id ℝ ℝ).smulRight C))
    simpa using this
  have K := twice_line ((inv_smooth.contDiffAt (pos_open.mem_nhds ph)).of_le
    (by norm_num) : ContDiffAt ℝ 2 inv h) l
  have near : ∀ᶠ s : ℝ in 𝓝 0, h+s • l ∈ Pos J := (Semi.near_dom (S := Q.semi) hH k).mono
    fun s hs => hs _
  have first := fun w => (twice_inverse (line h l) K (near.mono fun s hs v => Pos.left hs v) w).1
  simp only [zero_smul,add_zero] at first
  have each : ∀ j, ∃ c, Twice (fun s : ℝ => ⟪op (inv (h+s • l))
      (op (fderiv ℝ (inChart H i) x (ξ j)+s • fderiv ℝ (inChart k i) x (ξ j)) v),
        op (fderiv ℝ (inChart H i) x (ξ j)+s • fderiv ℝ (inChart k i) x (ξ j)) v⟫)
          (2*⟪op (fderiv ℝ (inChart k i) x (ξ j)) v,α j⟫-⟪op l (α j),α j⟫) c := fun j => by
    have T := twice_form (K.map op) (twice_op (line (fderiv ℝ (inChart H i) x (ξ j))
      (fderiv ℝ (inChart k i) x (ξ j))) v)
    simp only [zero_smul,add_zero] at T
    have e : ⟪op (fderiv ℝ inv h l) (op (fderiv ℝ (inChart H i) x (ξ j)) v)+
        op (inv h) (op (fderiv ℝ (inChart k i) x (ξ j)) v),op (fderiv ℝ (inChart H i) x (ξ j)) v⟫+
          ⟪op (inv h) (op (fderiv ℝ (inChart H i) x (ξ j)) v),op (fderiv ℝ (inChart k i) x (ξ j)) v⟫ =
            2*⟪op (fderiv ℝ (inChart k i) x (ξ j)) v,α j⟫-⟪op l (α j),α j⟫ := by
      rw [← hα j,first,inner_add_left,inner_neg_left,sa (inv h),sa (inv h),Pos.left ph,
        real_inner_comm (α j) (op (fderiv ℝ (inChart k i) x (ξ j)) v)]
      ring
    rw [e] at T
    exact ⟨_,T⟩
  choose c hc using each
  have T₁ := (Twice.sum Finset.univ fun j _ => hc j).const_smul (N.κ i)
  have T₂ := ((twice_form (Twice.const (op (Q.A.1 (N.c i x)))) (twice_op (line h l) v)).sub
    (Twice.const ⟪op (Q.B.1 (N.c i x)) v,v⟫)).const_smul t
  have D₂ := (T₁.add T₂).first
  have e : (fun s : ℝ => ⟪op ((Q.semi.val t (H+s • k)).1 (N.c i x)) v,v⟫) =ᶠ[𝓝 0] fun s =>
      N.κ i • ∑ j, ⟪op (inv (h+s • l))
        (op (fderiv ℝ (inChart H i) x (ξ j)+s • fderiv ℝ (inChart k i) x (ξ j)) v),
          op (fderiv ℝ (inChart H i) x (ξ j)+s • fderiv ℝ (inChart k i) x (ξ j)) v⟫+
        t • (⟪op (Q.A.1 (N.c i x)) (op (h+s • l) v),op (h+s • l) v⟫-
          ⟪op (Q.B.1 (N.c i x)) v,v⟫) := by
    filter_upwards [Semi.near_dom (S := Q.semi) hH k] with s hs
    rw [value_form Q t hs i hx hξ v]
    have j₁ : N.jet (H+s • k).1 i x = N.jet H.1 i x+s • N.jet k.1 i x := by
      rw [jet_add _ _ i hx,jet_smul _ _ i hx]
    have j₂ : ∀ η, fderiv ℝ (inChart (H+s • k) i) x η =
        fderiv ℝ (inChart H i) x η+s • fderiv ℝ (inChart k i) x η := fun η =>
      congrArg (fun z : Form J × (W →L[ℝ] Form J) => z.2 η) j₁
    simp only [j₂]
    rfl
  refine D₁.unique ((D₂.congr_of_eventuallyEq e).congr_deriv ?_)
  simp only [zero_smul,add_zero,zero_apply,zero_add,sub_zero,smul_eq_mul]
  rw [sa' (Q.A.1 (N.c i x)) (op l v)]; ring

end Force
end Net
end LeanK6.PeriodMaps.Harmonic.Elliptic
end
