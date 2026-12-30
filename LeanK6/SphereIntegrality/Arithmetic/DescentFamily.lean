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

public import LeanK6.SphereIntegrality.Arithmetic.Descent
public import LeanK6.SphereIntegrality.Arithmetic.PadicEmbedding

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Arithmetic extensions for a finite family of cohomologically rigid
representations under the stated geometric specialization hypotheses.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Constituent.Extension Adjoint
variable {G Δ X V : Type*} {Γ : Type} [Group G] [Group Δ] [Group Γ]
  [TopologicalSpace G] [TopologicalSpace Δ] [CompactSpace G] [T2Space Δ]
  [IsTopologicalGroup Δ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [Nontrivial V] {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* PadicAlgCl p)

theorem arithmetic_extension (ρ : G →* End ℂ V)
    (c : Lisse σ ρ) (irr : Irreducible ρ) (d : (Set.range (detChar ρ)).Finite)
    (A : MulAut G) (S : Split G Δ A) (k : S.geo.ker ≤ ρ.ker)
    (h : ∃ e : V ≃ₗ[ℂ] V, ∀ g v, e (ρ g v) = ρ (A g) (e v)) :
    ∃ F : Δ →* End ℂ V, Lisse σ F ∧ F.comp S.geo = ρ ∧ (Set.range (detChar F)).Finite := by
  obtain ⟨e,he⟩ := h
  obtain ⟨U,du,hu⟩ := normalize ρ A e he
  obtain ⟨R,b,r⟩ := procyclic ρ σ c irr A U du hu
  obtain ⟨F,hF,gF,dF⟩ := S.descent σ ρ R k c b U hu r du
  refine ⟨F,hF,gF,d.subset ?_⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨S.coord a, Units.ext (dF a).symm⟩

variable [Monoid.FG Γ] [Finite X] (s : Set Γ) (m : ℕ) (hm : 0 < m)
  (τ : X → Γ →* End ℂ V) (elig : ∀ x, Eligible s m (τ x))
include hm elig

theorem auxiliary (N : ℕ) :
    ∃ (l : ℕ) (_ : N < l) (hp : Fact l.Prime),
      letI := hp
      ∃ (φ : ℂ ≃+* PadicAlgCl l) (ρ : X → Completion Γ →* End ℂ V),
      ∀ x, Lisse φ (ρ x) ∧ (ρ x).comp (iota Γ) = τ x := by
  obtain ⟨n,hn⟩ := source_places s τ (fun x => (elig x).irr) (fun x => (elig x).rigid) (by
    intro x t ht
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [← map_pow]; exact (elig x).power ⟨t,ht⟩⟩)
  obtain ⟨l,hl,lp⟩ := Nat.exists_infinite_primes (max N n + 1)
  letI : Fact l.Prime := ⟨lp⟩
  let φ := (padicIso l).symm
  choose ρ e using fun x => extend_source φ (τ x) (hn l (by omega) φ x)
  exact ⟨l,by omega,inferInstance,φ,ρ,e⟩

theorem descend_family (det : ∀ x, (Set.range (detChar (τ x))).Finite)
    (ρ : X → Completion Γ →* End ℂ V)
    (r : ∀ x, Lisse σ (ρ x) ∧ (ρ x).comp (iota Γ) = τ x)
    (A : MulAut (Completion Γ)) (h : Preserves s m A) :
    ∃ n : ℕ, 0 < n ∧ ∀ (D : GoodFiber s m) [T2Space D.Δ]
      (S : Split (Completion Γ) D.Δ (A^n)),
      S.geo.comp (iota Γ) = D.δ → (∀ x, S.geo.ker ≤ (ρ x).ker) →
      ∃ F : X → D.Δ →* End ℂ V, ∀ x,
        Lisse σ (F x) ∧ (F x).comp D.δ = τ x ∧ (Set.range (detChar (F x))).Finite := by
  have hρ (x) : Eligible s m ((ρ x).comp (iota Γ)) := (r x).2.symm ▸ elig x
  obtain ⟨n,hn,he⟩ := intertwined σ s m hm ρ (fun x => (r x).1) A h hρ
  refine ⟨n,hn,?_⟩
  intro D _ S es ker
  have d (x) := det_finite σ (ρ x) (r x).1 (iota Γ) (dense Γ)
    (by rw [(r x).2]; exact det x)
  choose F t using fun x => arithmetic_extension σ (ρ x) (r x).1
    (extend_irred _ (hρ x).irr) (d x) (A^n) S (ker x) (he x)
  exact ⟨F,fun x => ⟨(t x).1,by rw [← es,← MonoidHom.comp_assoc,(t x).2.1,(r x).2],(t x).2.2⟩⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
