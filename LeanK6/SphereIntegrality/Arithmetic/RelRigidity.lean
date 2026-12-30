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

public import LeanK6.SphereIntegrality.Arithmetic.PrimeTo

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
First cohomology under tame specialization. An additive ℓ-adic
period vanishes on a closed kernel with no nontrivial prime-to-residue
quotient.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module
def ResidueKernel (r : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : OpenNormalSubgroup G, ¬ r ∣ Nat.card (G ⧸ H.toSubgroup) → H.toSubgroup = ⊤

namespace ResidueKernel
open IsUltrametricDist
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {l r : ℕ} [Fact l.Prime] [pr : Fact r.Prime] (a : G → PadicAlgCl l)
  (c : Continuous a) (p : ∀ x y, a (x * y) = a x + a y)

omit [IsTopologicalGroup G] in
theorem additive_zero : ∀ (p : ∀ x y, a (x*y) = a x + a y), a 1 = 0 := by
  intro hp
  have h := hp 1 1
  rw [one_mul] at h
  exact (add_left_cancel ((add_zero (a 1)).trans h)).symm

include p in
omit [IsTopologicalGroup G] in
theorem negative (g : G) : a g⁻¹ = -a g := by
  have h := p g⁻¹ g
  rw [inv_mul_cancel,additive_zero a p] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def disk (c : Continuous a) (p : ∀ x y, a (x*y) = a x+a y) {ε : ℝ} (h : 0 < ε) :
    OpenNormalSubgroup G where
  carrier := {x | ‖a x‖ < ε}
  one_mem' := by rw [Set.mem_setOf_eq,additive_zero a p,norm_zero]; exact h
  mul_mem' := by
    intro g k hg hk
    rw [Set.mem_setOf_eq,p]
    exact (norm_add_le_max _ _).trans_lt (max_lt hg hk)
  inv_mem' := by
    intro g hg
    rw [Set.mem_setOf_eq,negative a p,norm_neg]; exact hg
  isOpen' := isOpen_lt c.norm continuous_const
  isNormal' := ⟨by
    intro g hg x
    change ‖a (x*g*x⁻¹)‖ < ε
    rw [p,p,negative a p,add_comm (a x),add_assoc,add_neg_cancel,add_zero]
    exact hg⟩

include p in
omit [IsTopologicalGroup G] in
theorem scalar (x : G) (n : ℕ) : a (x^n) = n * a x := by
  induction n with
  | zero => simp [additive_zero a p]
  | succ n ih => rw [pow_succ,p,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

include p c in
theorem vanishes [CompactSpace G] (h : ResidueKernel r G) (hr : l.Coprime r) (x : G) :
    a x = 0 := by
  by_contra hn
  have hu : ‖(r : PadicAlgCl l)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)),PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr hr
  let H := disk a c p (norm_pos_iff.mpr hn)
  have proper : H.toSubgroup ≠ ⊤ := by
    intro eq
    have hx : x ∈ H.toSubgroup := eq.symm ▸ Subgroup.mem_top x
    exact lt_irrefl ‖a x‖ hx
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' r (not_not.mp (proper ∘ h H))
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective H.toSubgroup y
  have t : g^r ∈ H.toSubgroup := by
    apply (QuotientGroup.eq_one_iff (N:=H.toSubgroup) _).mp
    change QuotientGroup.mk' H.toSubgroup (g^r) = 1
    rw [map_pow,← hy,pow_orderOf_eq_one]
  change ‖a (g^r)‖ < ‖a x‖ at t
  rw [scalar a p,norm_mul,hu,one_mul] at t
  have eq : QuotientGroup.mk' H.toSubgroup g = 1 := (QuotientGroup.eq_one_iff _).mpr t
  rw [eq,orderOf_one] at hy
  exact pr.out.ne_one hy.symm

end ResidueKernel
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Descent of a differential to a tame quotient. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module
variable {G Δ V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l r : ℕ} [Fact l.Prime] [Fact r.Prime] (σ : ℂ ≃+* PadicAlgCl l)
  (ρ : Δ →* End ℂ V) (sp : G →* Δ) (h : ResidueKernel r sp.ker) (hr : l.Coprime r)
  (b : G → End ℂ V) (d : Differential (ρ.comp sp) b)
  (c : Lisse σ (block (ρ.comp sp) b d))

include h hr c in
theorem kernel_zero (cs : Continuous sp) (g : sp.ker) : b g.val = 0 := by
  have hk : IsClosed (sp.ker : Set G) := isClosed_eq cs continuous_const
  letI : CompactSpace sp.ker := isCompact_iff_compactSpace.mp hk.isCompact
  have e (u : sp.ker) : (ρ.comp sp) u.val = 1 := by
    rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp u.property,map_one]
  apply LinearMap.ext
  intro v
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  apply σ.injective
  rw [map_zero]
  let a := fun u : sp.ker => σ (f (b u.val v))
  have ca : Continuous a := by
    have xc := (c (0,v) (f.comp (LinearMap.fst ℂ V V))).comp
      (show Continuous (Subtype.val : sp.ker → G) from continuous_subtype_val)
    simpa only [Function.comp_def,block_apply,map_zero,zero_add,LinearMap.comp_apply,
      LinearMap.fst_apply] using xc
  refine ResidueKernel.vanishes a ca ?_ h hr g
  intro u w
  change σ (f (b (u.val*w.val) v)) = σ (f (b u.val v)) + σ (f (b w.val v))
  rw [d,e,e,mul_one,one_mul,LinearMap.add_apply,map_add,map_add]

include h hr c in
theorem descend_differential (cs : Continuous sp) (sur : Function.Surjective sp) :
    ∃ (B : Δ → End ℂ V) (dB : Differential ρ B),
      Lisse σ (block ρ B dB) ∧ ∀ g, B (sp g) = b g := by
  let s (x : Δ) := (sur x).choose
  have se (x) : sp (s x) = x := (sur x).choose_spec
  let B (x : Δ) := b (s x)
  have e (g : G) : B (sp g) = b g := by
    let k : sp.ker := ⟨s (sp g) * g⁻¹,by rw [MonoidHom.mem_ker,map_mul,se,map_inv,mul_inv_cancel]⟩
    have kg : s (sp g) = k.val * g := (inv_mul_cancel_right _ _).symm
    unfold B
    rw [kg,d,kernel_zero σ ρ sp h hr b d c cs k,zero_mul,zero_add,
      MonoidHom.comp_apply,MonoidHom.mem_ker.mp k.property,map_one,one_mul]
  have dB : Differential ρ B := by
    intro a x
    obtain ⟨u,rfl⟩ := sur a
    obtain ⟨v,rfl⟩ := sur x
    rw [← map_mul,e,e,e,d,MonoidHom.comp_apply,MonoidHom.comp_apply]
  refine ⟨B,dB,?_,e⟩
  have q := cs.isClosedMap.isQuotientMap cs sur
  intro v f
  apply q.continuous_iff.mpr
  have eq (g) : block ρ B dB (sp g) v = block (ρ.comp sp) b d g v := by
    obtain ⟨x,y⟩ := v
    rw [block_apply,block_apply,e,MonoidHom.comp_apply]
  simp only [Function.comp_def,eq]
  exact c v f

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Betti torsion rigidity is equivalent to rigidity against continuous geometric
deformations along the given inertia loops whenever the specialization kernel has no
prime-to-residue finite quotients.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {Γ Δ V : Type*} [Group Γ] [Group Δ] [TopologicalSpace Δ] [T2Space Δ]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l r : ℕ} [Fact l.Prime] [Fact r.Prime] (σ : ℂ ≃+* PadicAlgCl l)
  (ρ : Δ →* End ℂ V) (sp : Completion Γ →* Δ)
  (s : Set Γ)

def ContinuousRigid : Prop :=
  ∀ (b : Δ → End ℂ V) (d : Differential ρ b), Lisse σ (block ρ b d) →
    (∀ t : s, ∃ k : ℕ, 0 < k ∧ b (sp (iota Γ (t.val^k))) = 0) →
    ∃ W : End ℂ V, ∀ g, b g = W * ρ g - ρ g * W

theorem continuousRigid_iff [Monoid.FG Γ] (cs : Continuous sp) (sur : Function.Surjective sp)
    (h : ResidueKernel r sp.ker) (hr : l.Coprime r) (c : Lisse σ ρ) :
    ContinuousRigid σ ρ sp s ↔ TorsionRigid ((ρ.comp sp).comp (iota Γ)) s := by
  have C : Lisse σ (ρ.comp sp) := fun v f => (c v f).comp cs
  constructor
  · intro R b d per
    obtain ⟨B,D,E,L⟩ := profinite_derivative σ (ρ.comp sp) C _ rfl b d
    obtain ⟨T,dT,lT,eT⟩ := descend_differential σ ρ sp h hr B D L cs sur
    obtain ⟨W,hW⟩ := R T dT lT (by
      intro t
      obtain ⟨k,hk,hb⟩ := per t.val t.property
      exact ⟨k,hk,by rw [eT,E,hb]⟩)
    exact ⟨W,fun g => by rw [← E,← eT,hW]; rfl⟩
  intro R b d L per
  let B (g : Γ) := b (sp (iota Γ g))
  have D : Differential ((ρ.comp sp).comp (iota Γ)) B := by
    intro x y
    simp only [B,map_mul,MonoidHom.comp_apply]
    exact d _ _
  obtain ⟨W,hW⟩ := R B D (fun t ht => per ⟨t,ht⟩)
  refine ⟨W,fun g => ?_⟩
  obtain ⟨z,rfl⟩ := sur g
  apply LinearMap.ext
  intro v
  refine dense_vectors σ (fun t => b (sp t) v)
    (fun t => (W * ρ (sp t) - ρ (sp t) * W) v) ?_ ?_
    (fun x => LinearMap.congr_fun (hW x) v) z
  · intro f
    have zc := (L (0,v) (f.comp (LinearMap.fst ℂ V V))).comp cs
    simpa only [Function.comp_def,block_apply,map_zero,zero_add,LinearMap.comp_apply,
      LinearMap.fst_apply] using zc
  intro f
  simp only [LinearMap.sub_apply,End.mul_apply,map_sub]
  exact ((c v (f.comp W)).sub (c (W v) f)).comp cs

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
