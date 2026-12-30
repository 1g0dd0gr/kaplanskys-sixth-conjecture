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

public import LeanK6.ColoredSpheres.RelativeHomology.Lattice

@[expose] public section

/-!
The canonical cyclic peripheral family and the finite-dimensional
arithmetic implication. The parameter `arithmetic` specifies the geometric
integrality criterion over the coefficient field of the representation.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere
open Constituent Crossing

variable {Γ K V : Type*} [Group Γ] [Field K] [AddCommGroup V] [Module K V]

def meridian (s : Set Γ) (t : s) : Loops 1 →* Γ :=
  (zpowersHom Γ t.val).comp (Pi.evalMonoidHom _ 0)

theorem meridian_axis (s : Set Γ) (t : s) (i : Fin 1) :
    meridian s t (axis i) = t.val := by
  rw [Subsingleton.elim i 0]
  change t.val ^ (axis (0 : Fin 1) 0).toAdd = _
  simp [axis]

theorem meridian_sees (s : Set Γ) : Cochain.Sees s (meridian s) := by
  intro g hg
  exact ⟨⟨g,hg⟩,axis 0,1,1,one_ne_zero,by rw [meridian_axis,one_mul,inv_one,mul_one,pow_one]⟩

theorem meridian_disk (s : Set Γ) (t : s) (i : Fin 1) :
    DiskLift s (meridian s t (axis i)) := by
  rw [meridian_axis]
  refine ⟨{t.val},1,Set.finite_singleton _,one_ne_zero,?_,Set.singleton_subset_iff.mpr t.property,?_⟩
  · simp
  · rw [pow_one]
    exact Subgroup.subset_closure (Set.mem_singleton _)

/-- The test uses one meridian per twist. Stable reduction relates the
other local monodromies to these twists. -/
def Arithmetic (ρ : Γ →* Module.End K V) (s : Set Γ) : Prop :=
  ∀ g, ArithmeticStep ρ (fun _ : s => 1) (meridian s) g

theorem stable [CharZero K] [FiniteDimensional K V]
    (s : Set Γ) (r : ℕ) [NeZero r]
    (N : Subgroup Γ) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ψ : (Γ ⧸ N) →* Module.End K V)
    (rigid : Rigid (Adjoint.dualAction (Adjoint.conjAction ψ)))
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]
    (gen : ∃ F : Finset Γ, Subgroup.closure (F : Set Γ) = H ∧ (F : Set Γ) ⊆ s)
    (ordered : ((ordinary (ψ.comp (QuotientGroup.mk' N))).pull H.subtype).SplitAction)
    (arithmetic : Arithmetic (ψ.comp (QuotientGroup.mk' N)) s) (g : Γ) :
    StableLattice (ψ (QuotientGroup.mk' N g)) := by
  obtain ⟨F,hF,hg⟩ := gen
  let θ := ψ.comp (QuotientGroup.mk' N)
  have semi : (ordinary θ).SplitAction :=
    Period.split_of_finite_index (ordinary θ) H ordered
  have tors : ∀ t ∈ F, IsOfFinOrder (θ t) :=
    fun t ht => peripheral_torsion s r (NeZero.ne r) N ord ψ t (hg ht)
  have lift (i : s) (j : Fin 1) : Lift θ (meridian s i (axis j)) := by
    obtain ⟨B,m,fin,hm,hc,hB,hf⟩ := meridian_disk s i j
    exact ⟨B,m,fin,hm,hc,fun t ht => peripheral_torsion s r (NeZero.ne r) N ord ψ t (hB ht),hf⟩
  apply lattice_whole semi g
  intro w
  obtain ⟨sp⟩ := splits semi w
  apply arithmetic g w (Adjoint.finite_det w.act sp H F hF tors) _
    (meridians_zero s r N rels ord ψ sp rigid (fun _ : s => 1) (meridian s)
      lift (meridian_sees s))
  intro i
  obtain ⟨_,_,_,_,_,_,fin,_⟩ := common_cover sp (meridian s i) (lift i)
  exact fin

end LeanK6.PeriodMaps.Sphere
