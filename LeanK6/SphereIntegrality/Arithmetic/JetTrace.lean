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

public import LeanK6.SphereIntegrality.Arithmetic.TwistGeometric
public import LeanK6.SphereIntegrality.Arithmetic.FiberSpecialization
public import LeanK6.SphereIntegrality.Arithmetic.ClosedPointCriteria
public import LeanK6.SphereIntegrality.Arithmetic.JetQuotient

@[expose] public section

section
/-! # Degree zero comparison by finite arithmetic twists

Matching local characteristic polynomials on a dense family of tests
determines geometric irreducibility and all geometric Hom dimensions
between the arithmetic continuations in the rigidity argument.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.GoodFiber
open Module Prof Constituent Constituent.Extension Adjoint
set_option maxHeartbeats 1050000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 160000

variable {Γ : Type} [Group Γ] {s : Set Γ} {m : ℕ}
    (D : GoodFiber s m)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)

structure System (ρ : D.Δ →* End ℂ V) : Prop where
  live : Lisse σ ρ
  simple : Irreducible ρ
  det : (Set.range (detChar ρ)).Finite

variable (P : Set D.Δ) [D.G.Normal]
    (abelian : ∀ x y : D.Δ, (y*x)⁻¹*(x*y) ∈ D.G)
    (dense : Dense (Bridge.tested P))
    (F E R T : D.Δ →* End ℂ V) (f : D.System V φ F) (e : D.System V φ E)
    (r : D.System V σ R) (t : D.System V σ T) (a : ClosedPointPolynomials.Match P F R)
    (b : ClosedPointPolynomials.Match P E T) (irr : Irreducible (F.comp D.δ))
    (irr' : Irreducible (E.comp D.δ))

include dense f e r t a b in
theorem twist_data : Twist.Data R T σ φ F E (Bridge.tested P) :=
  ⟨dense,r.simple,r.det,t.det,r.live,t.live,f.live,e.live,
    fun x hx => (a.tested P F R x hx).symm,fun x hx => (b.tested P E T x hx).symm⟩

include abelian dense f r a irr in
theorem simple_geometric : Irreducible (R.comp D.δ) := by
  have data := D.twist_data V σ φ P dense F F R R f f r r a a
  apply irreducible_of_one _ _ (dense_semi σ R D.δ r.live D.G D.into D.dense
    (NormalSubgroupRestriction.restrict R D.G r.simple))
  rw [← D.hzero σ _ _ r.live r.live]
  exact data.geometric_scalar R σ φ F _ D.G abelian D.δ D.into irr

include abelian dense f e r t a b irr irr'

theorem nonzero_transfer (nz : HZero (R.comp D.δ) (T.comp D.δ) ≠ ⊥) :
    HZero (F.comp D.δ) (E.comp D.δ) ≠ ⊥ := by
  have data := D.twist_data V σ φ P dense E F T R e f t r b a
  rw [← D.hzero σ R T r.live t.live] at nz
  have eq := data.geometric_equal T R σ φ E F _ D.G abelian D.δ D.into nz
  intro zero
  have neq := (hzero_eq_zero _ _ irr irr').mp (Submodule.finrank_eq_zero.mpr zero)
  exact neq eq.symm

theorem same_zero :
    finrank ℂ (HZero (F.comp D.δ) (E.comp D.δ)) =
      finrank ℂ (HZero (R.comp D.δ) (T.comp D.δ)) := by
  have ir := D.simple_geometric V σ φ P abelian dense F R f r a irr
  have it := D.simple_geometric V σ φ P abelian dense E T e t b irr'
  by_cases z : HZero (F.comp D.δ) (E.comp D.δ) = ⊥
  · have zz : HZero (R.comp D.δ) (T.comp D.δ) = ⊥ := by
      by_contra n
      exact D.nonzero_transfer V σ φ P abelian dense F E R T f e r t a b irr irr' n z
    rw [z,zz]
  have nz := D.nonzero_transfer V φ σ P abelian dense R T F E r t f e
    (fun x hx => (a x hx).symm) (fun x hx => (b x hx).symm) ir it z
  rw [Twist.dim_one _ _ irr irr' z,Twist.dim_one _ _ ir it nz]

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.GoodFiber
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The operators on Hom and trace-zero endomorphisms and the geometric continuous
cohomology groups in degrees zero and one are defined on the special fibre.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

namespace GoodFiber
open Module Prof
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
    {s : Set Γ} {m r : ℕ} (D : GoodFiber s m) (P : D.Specialization r)
    {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* PadicAlgCl l)
    (ρ θ : D.Δ →* End ℂ V)

variable [FiniteDimensional ℂ V] [Nontrivial V]

def adjTrace (x : D.Δ) := LinearMap.trace ℂ (ClosedPointPolynomials.Traceless V)
  (ClosedPointPolynomials.restricted (ρ x) (ρ x⁻¹) (by rw [← map_mul,inv_mul_cancel,map_one]))

def AdjFormula : Prop := ∃ A : Graded D.q,
    (∀ n, 0 < n → A.moment n = D.counts (D.adjTrace ρ) n) ∧
    A.count 1 = finrank ℂ (Jet.HOne σ (ρ.comp D.G.subtype) (Jet.up P.sp (Jet.powers s m)))

variable [Monoid.FG Γ]
    [T2Space D.Δ] [Fact r.Prime] (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)]

theorem first (gen : Subgroup.closure s = H) (pos : 0 < m)
    (hr : l.Coprime r) (c : Lisse σ ρ)
    (e : ∀ t : s, ρ (D.δ (t.val ^ m)) = 1) :
    finrank ℂ (Jet.HOne σ (ρ.comp D.G.subtype) (Jet.up P.sp (Jet.powers s m))) =
      finrank ℂ (Parabolic (ρ.comp D.δ) s) := by
  have eq : Jet.restricted (ρ.comp D.G.subtype) P.sp = ρ.comp D.δ := by
    ext g v
    exact LinearMap.congr_fun (congrArg ρ (P.point g)) v
  let B : Jet.PeriodClasses (Jet.restricted (ρ.comp D.G.subtype) P.sp) s m :=
    { H := H, generated := gen, pos := pos, identity := fun t => by rw [eq]; exact e t }
  rw [← eq]
  exact Jet.dimension σ (ρ.comp D.G.subtype) P.sp P.cont P.onto P.tame hr
    (fun v f => (c v f).comp continuous_subtypeVal) B

theorem compare {X : Type*} (R : X → D.Δ →* End ℂ V)
    (gen : Subgroup.closure s = H) (pos : 0 < m)
    (hr : l.Coprime r) (c : ∀ x, Lisse σ (R x))
    (b : ∀ x, (∀ t : s, R x (D.δ (t.val^m)) = 1) → D.AdjFormula P σ (R x)) :
    D.Comparison R := by
  constructor
  intro x ht
  obtain ⟨A,h,e⟩ := b x ht
  refine ⟨A,?_,e.trans (D.first P σ (R x) H gen pos hr (c x) ht)⟩
  have eq : D.adjTrace (R x) = D.reduced (R x) := by
    funext g
    exact ClosedPointPolynomials.restricted_trace _ _ _
  rwa [eq] at h

end GoodFiber
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
