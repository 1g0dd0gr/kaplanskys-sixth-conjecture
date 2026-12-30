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

public import LeanK6.InvariantTensors.Contractions.Alternating

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Product-GL FFT for arbitrary mixed arities and all ranks (including zero) -/
noncomputable section
set_option maxHeartbeats 650000
namespace LeanK6.IntegralTensors
namespace Permutation
open Equiv
variable {k d : ℕ} {σ τ π : Perm (Fin k)}
namespace Frame
variable {n : ℕ} (F : Frame n) {K : Type*} [Field K]

def clean := {π : F.Shuffles // ∀ c, Retained (F.rank c) (π c)}

instance : Finite F.clean := by unfold clean; infer_instance
noncomputable instance : Fintype F.clean := Fintype.ofFinite _

theorem clean_spans (K : Type*) [Field K] (π : F.Shuffles) :
    F.shuffler K π ∈ Submodule.span K (Set.range (fun z : F.clean => F.shuffler K z.val)) := by
  classical
  let M := Submodule.span K (Set.range (fun z : F.clean => F.shuffler K z.val))
  change _ ∈ M
  induction π using WellFounded.induction (measure F.score).wf with
  | h π ih =>
    by_cases h : ∀ c, Retained (F.rank c) (π c)
    · exact Submodule.subset_span ⟨⟨π,h⟩,rfl⟩
    unfold Retained at h
    push Not at h
    obtain ⟨c,i,m,hc,hm⟩ := h
    obtain ⟨s,hs,_,_,hd⟩ := decreasing hc
    have hsum := F.alternating (K:=K) π c s (by omega)
    let L := fun a : supported s => weight K a.val • F.shuffler K (π * F.patch c a.val)
    have hl : L 1 = F.shuffler K π := by
      change weight K 1 • F.shuffler K (π * F.patch c 1) = _
      rw [weight_one,patch,Pi.mulSingle_one,mul_one,one_smul]
    change ∑ a, L a = 0 at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1),hl] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    apply M.neg_mem
    refine M.sum_mem fun a ha => M.smul_mem _ (ih _ ?_)
    exact F.lower_score π c s hd a (Finset.mem_erase.mp ha).1

theorem find_drop {π τ : F.Shuffles} (h : π ≠ τ) (hle : F.score π ≤ F.score τ) :
    ∃ c, LexSmaller (π c) (τ c) := by
  by_contra! hn
  obtain ⟨c,hc⟩ := Function.ne_iff.mp h
  apply hle.not_gt
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨c,Finset.mem_univ _,?_⟩
  · by_cases hb : π b = τ b
    · rw [hb]
    exact (lex_lt ((lex_total hb).resolve_left (hn b))).le
  exact lex_lt ((lex_total hc).resolve_left (hn c))

abbrev total := Fintype.card F.clean

theorem ordered_clean :
    ∃ e : Fin F.total ≃ F.clean,
      ∀ i j, i < j → ∃ c, LexSmaller ((e j).val c) ((e i).val c) := by
  let g : F.clean → Lex (ℕᵒᵈ × Fin F.total) :=
    fun a => toLex (OrderDual.toDual (F.score a.val), Fintype.equivFin F.clean a)
  have hg : Function.Injective g := by
    intro x y e
    exact (Fintype.equivFin F.clean).injective (congrArg (fun z => (ofLex z).2) e)
  letI : LinearOrder F.clean := LinearOrder.lift' g hg
  let e := Fintype.orderIsoFinOfCardEq F.clean rfl
  refine ⟨e.toEquiv,fun i j hij => F.find_drop ?_ ?_⟩
  · intro h
    exact hij.ne' (e.injective (Subtype.ext h))
  have h : g (e i) < g (e j) := e.strictMono hij
  rcases Prod.Lex.lt_iff.mp h with h | ⟨h,_⟩
  · exact (show F.score (e j).val < F.score (e i).val from h).le
  exact (show F.score (e i).val = F.score (e j).val from h).symm.le

def sorted : Frame F.total where
  factors := F.factors
  size := F.size
  rank := F.rank
  perm := fun i => (F.ordered_clean.choose i).val
  valid := fun i => (F.ordered_clean.choose i).property
  ordered := F.ordered_clean.choose_spec

theorem straightens {M : Matrix F.Word F.Word K}
    (h : M ∈ Submodule.span K (Set.range (F.shuffler K))) :
    ∃ c : Fin F.total → K, M = F.sorted.operator c := by
  classical
  have hc : M ∈ Submodule.span K (Set.range (fun z : F.clean => F.shuffler K z.val)) :=
    (Submodule.span_le.mpr (by rintro _ ⟨π,rfl⟩; exact F.clean_spans K π)) h
  obtain ⟨a,he⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hc
  refine ⟨fun i => a (F.ordered_clean.choose i),?_⟩
  rw [← he,← F.ordered_clean.choose.sum_comp]
  ext x y
  rw [Matrix.sum_apply]
  change ∑ i, _ = ∑ i, (F.sorted.units i x y : K) * a (F.ordered_clean.choose i)
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_apply,smul_eq_mul,mul_comm]
  congr 1
  change (if F.sorted.applyPerm i y = x then (1:K) else 0) = _
  unfold units
  split_ifs <;> simp

end Frame
end Permutation

namespace Orbit
open LeanK6.GroundField Permutation

theorem fft {I J : Type*} [Finite I] (d : I → ℕ) (s t : J → List I)
    (p : ℕ) [Fact p.Prime] : FFT d s t p := by
  classical
  intro r j T hi
  by_cases hz : T = 0
  · exact Or.inl hz
  obtain ⟨F,⟨B⟩⟩ := first_placement d s t p j hi hz
  obtain ⟨c,hc⟩ := F.straightens (B.schur_weyl hi)
  let D : Placement d s t j F.sorted :=
    ⟨B.color,B.dim,B.outputs,B.inputs,B.out_label,B.in_label⟩
  exact Or.inr ⟨F.total,F.sorted,D,c,hc⟩


end Orbit
end LeanK6.IntegralTensors
