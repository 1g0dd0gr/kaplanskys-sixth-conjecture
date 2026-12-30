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

public import LeanK6.SphereIntegrality.Arithmetic.DescentFamily
public import LeanK6.SphereIntegrality.Arithmetic.CompactBasis
public import LeanK6.SphereIntegrality.Arithmetic.JetTrace

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The arithmetic extension has a model over the valuation ring of a
finite extension of the auxiliary prime field. The finite field of
coefficients is obtained before invoking any companion theorem. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof
variable {Γ Δ V : Type*} [Group Γ] [Monoid.FG Γ] [Group Δ] [TopologicalSpace Δ]
  [IsTopologicalGroup Δ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* PadicAlgCl l)

theorem Split.finite_dense {A : MulAut (Completion Γ)}
    (S : Split (Completion Γ) Δ A) :
    ∃ H : Subgroup Δ, Group.FG H ∧ DenseRange H.subtype := by
  let f := S.geo.comp (iota Γ)
  let g := S.sec.comp (iota Cyclic)
  let H := f.range ⊔ g.range
  letI : Group.FG Γ := Group.fg_iff_monoid_fg.mpr inferInstance
  have fh : f.range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  have gh : g.range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  refine ⟨H,(Group.fg_iff_subgroup_fg H).mpr (fh.sup gh),?_⟩
  intro x
  have e : Set.range H.subtype = (H : Set Δ) := by
    ext y
    exact ⟨by rintro ⟨t,rfl⟩; exact t.property,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  rw [e]
  obtain ⟨a,ha⟩ := S.onto x
  have u : S.geo a ∈ H.topologicalClosure := by
    refine (dense Γ).induction_on a
      (H.isClosed_topologicalClosure.preimage S.cg) ?_
    intro t
    apply H.le_topologicalClosure
    exact (show f.range ≤ H from le_sup_left) ⟨t,rfl⟩
  have v : S.sec (S.deg x) ∈ H.topologicalClosure := by
    refine (dense Cyclic).induction_on (S.deg x)
      (H.isClosed_topologicalClosure.preimage S.cs) ?_
    intro t
    apply H.le_topologicalClosure
    exact (show g.range ≤ H from le_sup_right) ⟨t,rfl⟩
  exact ha ▸ H.topologicalClosure.mul_mem u v

def LocalModel (ρ : Δ →* End ℂ V) :=
  ∃ (b : Basis (Index V) ℂ V) (L : IntermediateField ℚ_[l] (PadicAlgCl l)),
    FiniteDimensional ℚ_[l] L ∧
      ∀ g i j, matrixIn σ b (ρ g) i j ∈ L ∧ ‖matrixIn σ b (ρ g) i j‖ ≤ 1

omit [IsTopologicalGroup Δ] in
theorem local_model [CompactSpace Δ] (ρ : Δ →* End ℂ V)
    (c : Lisse σ ρ) (H : Subgroup Δ) [Group.FG H] (d : DenseRange H.subtype) :
    LocalModel σ ρ := by
  obtain ⟨b,hb⟩ := Bridge.compact_basis σ ρ c
  let F := (matrixIn σ b).toMonoidHom.comp ρ
  letI : Monoid.FG H := Group.fg_iff_monoid_fg.mp inferInstance
  obtain ⟨L,hL,eL⟩ := finite_coefficients (F.comp H.subtype)
  letI : NormedAlgebra ℚ_[l] (PadicAlgCl l) :=
    ⟨fun r x => by rw [Algebra.smul_def,norm_mul,PadicAlgCl.norm_extends]⟩
  let M := L.toSubalgebra.toSubmodule
  letI : FiniteDimensional ℚ_[l] M := hL
  have cm : IsClosed (L : Set (PadicAlgCl l)) := M.closed_of_finiteDimensional
  have cf : Continuous F := (lisse_iff_in σ b ρ).mp c
  refine ⟨b,L,hL,fun g i j => ⟨?_,?_⟩⟩
  · exact d.induction_on g (cm.preimage (cf.matrix_elem i j)) fun t => eL t i j
  rw [matrixIn_apply]
  exact hb g i j

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Finite-field hypotheses for companions at closed points of a single arithmetically
irreducible representation with finite determinant.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace GoodFiber
open Module Prof Constituent Constituent.Extension Adjoint
variable {Γ : Type} [Group Γ] {s : Set Γ} {m r : ℕ}
    (D : GoodFiber s m) (P : D.Specialization r)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)

structure Cohomology : Prop where
  adjoint : ∀ ρ, D.System V σ ρ → Irreducible (ρ.comp D.δ) → (∀ t : s, ρ (D.δ (t.val^m)) = 1) →
    D.AdjFormula P σ ρ

structure Laws where
  places : Set D.Δ
  points : ∀ n, 0 < n → ∀ i, ClosedPointPolynomials.Over places (D.frob n i)
  existence : ∀ ρ, D.System V φ ρ → LocalModel φ ρ → (∀ t : s, ρ (D.δ (t.val^m)) = 1) →
    ∃ θ, D.System V σ θ ∧ ClosedPointPolynomials.Match places ρ θ ∧ Dense (Bridge.tested places)
  curves : ∀ ρ θ, D.System V φ ρ → D.System V σ θ → ClosedPointPolynomials.Match places ρ θ →
    (∀ t : s, ρ (D.δ (t.val^m)) = 1) →
    ∀ t : s, ∃ B : ClosedPointPolynomials.Probe D.Δ places,
      Nonempty (B.TraceFormula ρ _ _ (D.normalize t)) ∧
      Nonempty (B.TraceFormula θ _ _ (D.normalize t))
  left : D.Cohomology P V φ
  right : D.Cohomology P V σ

theorem compatible {X : Type*} (L : D.Laws P V σ φ)
    (F T : X → D.Δ →* End ℂ V) (f : ∀ x, D.System V φ (F x)) (t : ∀ x, D.System V σ (T x))
    (h : ∀ x, ClosedPointPolynomials.Match L.places (F x) (T x))
    (u : ∀ x, ∀ a : s, F x (D.δ (a.val^m)) = 1) :
    D.Compatible F T := by
  refine ⟨fun x n hn i => ((h x).over _ _ _ _ (L.points n hn i)).1,
    fun x n hn i => ((h x).over _ _ _ _ (L.points n hn i)).2,?_⟩
  intro x a
  obtain ⟨B,⟨b⟩,⟨c⟩⟩ := L.curves (F x) (T x) (f x) (t x) (h x) (u x) a
  exact B.local_factor _ _ (h x) _ _ (D.normalize a) (u x a) b c

theorem at_fiber [Monoid.FG Γ] [T2Space D.Δ] [Fact r.Prime]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure s = H)
    (pos : 0 < m) (pr : p.Coprime r) (lr : l.Coprime r)
    {A : MulAut (Completion Γ)} (S : Split (Completion Γ) D.Δ A)
    [D.G.Normal] (abelian : ∀ x y : D.Δ, (y*x)⁻¹*(x*y) ∈ D.G)
    (L : D.Laws P V σ φ) : AtFiber s m V σ φ D := by
  intro F h
  obtain ⟨K,fk,d⟩ := S.finite_dense
  letI : Group.FG K := fk
  have f (x : collection s m V) : D.System V φ (F x) := by
    refine ⟨(h x).1,?_,(h x).2.1⟩
    intro U u
    exact (h x).2.2.1 U (fun g => u (D.δ g))
  choose T t e dense using fun x =>
    L.existence (F x) (f x) (local_model φ (F x) (f x).live K d) (h x).2.2.2
  refine ⟨T,fun x => (t x).live,fun x => (t x).simple,
    D.compatible P V σ φ L F T f t e (fun x => (h x).2.2.2),?_,?_,?_⟩
  · intro x y
    exact D.same_zero V σ φ _ abelian (dense x) _ _ _ _ (f x) (f y) (t x) (t y)
      (e x) (e y) (h x).2.2.1 (h y).2.2.1
  · exact D.compare P φ H F gen pos lr (fun x => (f x).live)
      (fun x => L.left.adjoint _ (f x) (h x).2.2.1)
  exact D.compare P σ H T gen pos pr (fun x => (t x).live)
    (fun x => L.right.adjoint _ (t x) (D.simple_geometric V σ φ _ abelian (dense x)
      (F x) (T x) (f x) (t x) (e x) (h x).2.2.1))

end GoodFiber
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
