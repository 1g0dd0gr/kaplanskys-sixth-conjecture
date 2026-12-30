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

public import LeanK6.Rigidity.Cohomology.Sphere.LiftSmooth
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.SphereDescent
open Polynomial Set
open scoped Classical BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 5900
set_option maxRecDepth 4800
variable {G A:Type} [Group G] [Fintype G] [CommRing A] [Algebra ℂ A]
  (σ:G→*(A≃ₐ[ℂ]A))


theorem avoid_zero {M V I:Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
    (L:I→M→ₗ[ℂ]V) (sep:∀i,∃b,L i b≠0) (S:Finset I) :
    ∃a,∀i∈S,L i a≠0:=by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨a,ha⟩:=ih
    obtain ⟨b,hb⟩:=sep i
    have ban (j:I) : ∃z:ℂ,∀t:ℂ,L j b≠0→L j (a+t•b)=0→t=z:=by
      by_cases h:∃t:ℂ,L j (a+t•b)=0
      · obtain ⟨t,e⟩:=h
        refine ⟨t,fun u hu w=>?_⟩
        rw [map_add,map_smul] at w e
        exact (smul_left_injective ℂ hu) (add_left_cancel (w.trans e.symm))
      · exact ⟨0,fun t _ ht=>False.elim (h ⟨t,ht⟩)⟩
    choose z hz using ban
    obtain ⟨t,ht⟩:=Infinite.exists_notMem_finset ((insert i S).image z)
    refine ⟨a+t•b,fun j hj w=>?_⟩
    by_cases h:L j b=0
    · rw [map_add,map_smul,h,smul_zero,add_zero] at w
      rcases Finset.mem_insert.mp hj with (rfl|hj)
      · exact hb h
      · exact ha j hj w
    exact ht (Finset.mem_image.mpr ⟨j,hj,(hz j t h w).symm⟩)

theorem sep_map {F:Type} [CommRing F] [Nontrivial F] [Algebra ℂ F] (p:A→ₐ[ℂ]F)
    (free:∀g:G,g≠1→Ideal.span (Set.range fun a=>σ g a - a)=⊤) (g h:G) (ne:g≠h) :
    ∃a:A,p (σ g a) ≠ p (σ h a):=by
  by_contra! H
  have d : Ideal.span (Set.range fun a=>σ (g*h⁻¹) a - a) ≤ RingHom.ker p.toRingHom:=by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have e := H (σ h⁻¹ a)
    rw [map_mul]
    change p (σ g (σ h⁻¹ a) - a) = 0
    rw [map_sub,sub_eq_zero,e]
    change p ((σ h * σ h⁻¹) a)=_
    rw [←map_mul,mul_inv_cancel,map_one];rfl
  rw [free _ (fun a=>ne (mul_inv_eq_one.mp a))] at d
  have k:p 1=0:= d (Submodule.mem_top (x:=1))
  exact one_ne_zero ((map_one p).symm.trans k)

theorem full_orbit {F:Type} [CommRing F] [Nontrivial F] [Algebra ℂ F] (p:A→ₐ[ℂ]F)
    (free:∀g:G,g≠1→Ideal.span (Set.range fun a=>σ g a - a)=⊤) :
    ∃a:A, Function.Injective fun g:G=>p (σ g a):=by
  let I:Type:={x:G×G // x.1≠x.2}
  let L:I→A→ₗ[ℂ]F := fun x =>
    (p.comp (σ x.val.1).toAlgHom).toLinearMap - (p.comp (σ x.val.2).toAlgHom).toLinearMap
  have sep (i:I):∃a,L i a≠0:=by
    obtain ⟨a,e⟩:=sep_map σ p free _ _ i.property
    exact ⟨a,sub_ne_zero.mpr e⟩
  obtain ⟨a,h⟩:=avoid_zero L sep Finset.univ
  exact ⟨a,fun {g h'} e=>by_contra fun ne=>h ⟨⟨g,h'⟩,ne⟩ (Finset.mem_univ _) (sub_eq_zero.mpr e)⟩

def denom (a:A):A:=∏g:G,∏h:G,if g=h then 1 else σ g a - σ h a

theorem denom_fix (a:A) (u:G):σ u (denom σ a)=denom σ a:=by
  simp only [denom,map_prod,apply_ite,map_one,map_sub]
  refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ ?_
  intro g
  refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ ?_
  intro h
  simp [map_mul]

theorem denom_not_zero {F:Type} [CommRing F] [IsDomain F] [Algebra ℂ F] (p:A→ₐ[ℂ]F)
    (free:∀g:G,g≠1→Ideal.span (Set.range fun a=>σ g a - a)=⊤) :
    ∃a:A,p (denom σ a)≠0:=by
  obtain ⟨a,ha⟩:=full_orbit σ p free
  refine ⟨a,?_⟩
  simp only [denom,map_prod,apply_ite,map_one,map_sub]
  apply Finset.prod_ne_zero_iff.mpr
  intro g _
  apply Finset.prod_ne_zero_iff.mpr
  intro h _
  split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (ha.ne ‹_›)

end LeanK6.SphereDescent
end
