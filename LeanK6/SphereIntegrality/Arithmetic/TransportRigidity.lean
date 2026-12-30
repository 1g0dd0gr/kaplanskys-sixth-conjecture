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

public import LeanK6.SphereIntegrality.Arithmetic.Invariant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Invariance of Betti torsion rigidity under continuous automorphisms of the profinite
completion preserving ramification.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] {p : ℕ}
  [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)
  (s : Set Γ) (m : ℕ) (hm : 0 < m)

section
variable (τ : Γ →* End ℂ V) (b : Γ → End ℂ V) (db : Differential τ b)

include db in
theorem diff_power (g : Γ) (hg : τ g = 1) (n : ℕ) :
    b (g ^ n) = n • b g := by
  induction n with
  | zero => rw [pow_zero,zero_smul,diff_one τ b db]
  | succ n ih => rw [pow_succ,db,ih,map_pow,hg,one_pow,mul_one,one_mul,add_nsmul,one_nsmul]

include db in
theorem diff_vanish (t : Γ) {m k : ℕ} (e : τ (t^m) = 1) (hk : 0 < k) (h : b (t^k) = 0) :
    b (t^m) = 0 := by
  have zero (n : ℕ) : b ((t^k)^n) = 0 := by
    induction n with
    | zero => rw [pow_zero,diff_one τ b db]
    | succ n ih => rw [pow_succ,db,ih,h,zero_mul,mul_zero,zero_add]
  have v := zero m
  rw [← pow_mul,mul_comm,pow_mul,diff_power τ b db _ e,← Nat.cast_smul_eq_nsmul ℂ] at v
  exact (smul_eq_zero.mp v).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

end

theorem block_eq (τ : Γ →* End ℂ V) (b : Γ → End ℂ V)
    (d : Differential τ b) (g : Γ) :
    block τ b d g = 1 ↔ τ g = 1 ∧ b g = 0 := by
  constructor
  · intro e
    constructor <;> apply LinearMap.ext <;> intro v
    · have h := LinearMap.congr_fun e (v,0)
      rw [block_apply,map_zero,add_zero,End.one_apply] at h
      exact congrArg Prod.fst h
    · have h := LinearMap.congr_fun e (0,v)
      rw [block_apply,map_zero,zero_add,End.one_apply] at h
      exact congrArg Prod.fst h
  rintro ⟨r,t⟩
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [block_apply,r,t]
  simp

theorem derivative_continuous (ρ : Completion Γ →* End ℂ V)
    (b : Completion Γ → End ℂ V) (d : Differential ρ b) (c : Lisse σ (block ρ b d))
    (v : V) (l : Dual ℂ V) : Continuous fun g => σ (l (b g v)) := by
  have h := c (0,v) (l.comp (LinearMap.fst ℂ V V))
  simpa only [block_apply,map_zero,zero_add,LinearMap.comp_apply,LinearMap.fst_apply] using h

variable [Monoid.FG Γ] [FiniteDimensional ℂ V] (ρ : Completion Γ →* End ℂ V)
  (c : Lisse σ ρ) (A : MulAut (Completion Γ)) (h : Preserves s m A)
  (hp : Eligible s m (ρ.comp (iota Γ)))

include hm c h hp in
theorem moved_rigid : TorsionRigid (moved ρ A) s := by
  intro b d per
  have tpow := moved_power σ s m ρ c A h hp.power
  obtain ⟨B,D,E,C⟩ := profinite_derivative σ (conjugate ρ A)
    (conjugate_lisse σ ρ c A h.cont) (moved ρ A) rfl b d
  have ker : relations s m ≤ (block (conjugate ρ A) B D).ker := by
    apply (closed_relations σ s m _ C).mp
    intro t
    obtain ⟨k,hk,hk'⟩ := per t.val t.property
    refine (block_eq _ _ _ _).mpr ⟨tpow t,?_⟩
    rw [E]
    exact diff_vanish _ _ d t.val (tpow t) hk hk'
  let b' (x : Γ) := B (A.symm (iota Γ x))
  have d' : Differential (ρ.comp (iota Γ)) b' := by
    intro g x
    dsimp only [b',MonoidHom.comp_apply]
    rw [map_mul,map_mul,D]
    simp only [conjugate,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]
  have per' (t : Γ) (ht : t ∈ s) : ∃ k : ℕ, 0 < k ∧ b' (t^k) = 0 := by
    have ht' : iota Γ (t^m) ∈ relations s m :=
      (Subgroup.normalClosure _).le_topologicalClosure
        (Subgroup.subset_normalClosure ⟨⟨t,ht⟩,rfl⟩)
    have el : A.symm (iota Γ (t^m)) ∈ relations s m := (h.ram _).mp (by
      rw [MulEquiv.apply_symm_apply]; exact ht')
    exact ⟨m,hm,((block_eq _ _ _ _).mp (ker el)).2⟩
  obtain ⟨W,hW⟩ := hp.rigid b' d' per'
  have inner (g : Completion Γ) : B (A.symm g) = W * ρ g - ρ g * W := by
    apply LinearMap.ext
    intro v
    refine dense_vectors σ (fun t => B (A.symm t) v) (fun t => (W * ρ t - ρ t * W) v)
      (fun l => (derivative_continuous σ _ _ D C v l).comp h.inv) ?_
      (fun a => LinearMap.congr_fun (hW a) v) g
    intro l
    simp only [LinearMap.sub_apply,End.mul_apply,map_sub]
    exact (c v (l.comp W)).sub (c (W v) l)
  refine ⟨W,fun x => ?_⟩
  have wx := inner (A (iota Γ x))
  rw [MulEquiv.symm_apply_apply,E] at wx
  exact wx

include hm c h hp in
theorem moved_eligible : Eligible s m (moved ρ A) :=
  ⟨moved_irr σ ρ c A h.cont hp.irr,moved_power σ s m ρ c A h hp.power,
    moved_rigid σ s m hm ρ c A h hp⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
