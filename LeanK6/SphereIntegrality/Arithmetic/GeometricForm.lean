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

public import LeanK6.SphereIntegrality.Arithmetic.ArithmeticExtension
public import LeanK6.SphereIntegrality.Arithmetic.Exhaustion
public import LeanK6.SphereIntegrality.Arithmetic.CohomologicalRigidity

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Finite-field hypotheses for the colored sphere, including good
spread, comparison of cohomology, and the companions condition.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Constituent
open Constituent.Extension

universe u v
variable {Γ : Type} [Group Γ] (s : Set Γ) (m : ℕ)
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

def Reductions : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l), p < l →
    ∀ N : ℕ, ∃ r : ℕ, r.Prime ∧ N < r ∧
    ∃ A : MulAut (Completion Γ), InertiaAction s A ∧
    ∀ n : ℕ, 0 < n → ∃ (D : GoodFiber s m) (_ : T2Space D.Δ) (_ : TotallyDisconnectedSpace D.Δ)
      (S : Sequence (Completion Γ) D.Δ (A^n)),
      S.geo.comp (iota Γ) = D.δ ∧ D.G = S.deg.ker ∧ ResidueKernel.OnCovers S.geo.ker r ∧
      ∀ P : D.Specialization r, Nonempty (D.Laws P V σ φ)

theorem Reductions.transport [Monoid.FG Γ] (h : Reductions s m V)
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure s = H)
    (pos : 0 < m) : Transport s m V := by
  apply transport_of_good s m V pos
  intro p l hp hl σ φ pl N
  obtain ⟨r,hr,large,A,a,u⟩ := h p l σ φ pl (max N l)
  have lr : l < r := lt_of_le_of_lt (le_max_right _ _) large
  have pr := lt_trans pl lr
  letI : Fact r.Prime := ⟨hr⟩
  refine ⟨r,hr,lt_of_le_of_lt (le_max_left _ _) large,A,a,?_⟩
  intro n hn
  obtain ⟨D,dd,td,S,e,k,t,b⟩ := u n hn
  letI : T2Space D.Δ := dd
  letI : TotallyDisconnectedSpace D.Δ := td
  obtain ⟨P⟩ := D.specialization S e k t
  obtain ⟨L⟩ := b P
  obtain ⟨W,_⟩ := S.split
  letI : D.G.Normal := k.symm ▸ (inferInstance : S.deg.ker.Normal)
  have comm (x y : Hat) : x*y = y*x := by
    refine (dense Cyclic).induction_on x
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) ?_
    intro a
    refine (dense Cyclic).induction_on y
      (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) ?_
    intro b
    change iota Cyclic a * iota Cyclic b = iota Cyclic b * iota Cyclic a
    rw [← map_mul,← map_mul,mul_comm]
  have abelian (x y : D.Δ) : (y*x)⁻¹*(x*y) ∈ D.G := by
    rw [k,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,comm (S.deg y),inv_mul_cancel]
  exact ⟨D,dd,td,S,e,k,ResidueKernel.primeTo r _ t,
    D.at_fiber P V σ φ H gen pos ((Nat.coprime_primes hp.out hr).mpr pr.ne)
      ((Nat.coprime_primes hl.out hr).mpr lr.ne) W abelian L⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
/-!
# Arithmetic rigidity and the spectral conclusion of §4.6

The hypothesis `Reductions s r V` gives geometric specializations,
matching Frobenius data over finite fields, and trace formulas.
Descent to a finite list of characters yields the invariant lattice.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Module Constituent Crossing
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 160000

variable {Γ : Type} [Group Γ] [Group.FG Γ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {s : Set Γ} {r : ℕ} [NeZero r]
    (H : Subgroup Γ) [H.Normal] [Finite (Γ ⧸ H)] (gen : Subgroup.closure s = H)

include gen

theorem form_of_local_vanishing [Nontrivial V] (τ : Γ →* End ℂ V)
    (irr : Constituent.Extension.Irreducible τ) (power : ∀ t : s, τ (t.val^r) = 1)
    (van : Cochain.localKernel (Adjoint.adj τ)
      (axes (fun _ : s => 1) (meridian s)) = ⊥)
    (data : Reductions s r V) : Common.ProjectiveForm τ := by
  letI : Monoid.FG Γ := Group.fg_iff_monoid_fg.mp inferInstance
  have fin (t : s) : (Set.range (τ.comp (meridian s t))).Finite := by
    apply finite_image r
    intro j
    rw [MonoidHom.comp_apply, meridian_axis, ← map_pow, power]
  have ready : Eligible s r τ :=
    ⟨irr,power,rigid_of_parabolic τ s H gen fin van⟩
  exact Eligible.projective H gen ready
    (Reductions.transport s r V data H gen (NeZero.pos r))

variable (N : Subgroup Γ) [N.Normal]
    (rels : N ≤ Subgroup.normalClosure ((fun t => t ^ r) '' s))
    (ord : ∀ t ∈ s, t ^ r ∈ N)
    (ψ : (Γ ⧸ N) →* End ℂ V)
    (rigid : Rigid (Adjoint.dualAction (Adjoint.conjAction ψ)))
    (ordered : ((ordinary (ψ.comp (QuotientGroup.mk' N))).pull H.subtype).SplitAction)
    (data : ∀ w : Simple (ψ.comp (QuotientGroup.mk' N)), Reductions s r w.W)

include rels ord rigid ordered data

theorem lattice_of_reductions :
    ∃ S : Submodule ℤ V, S.FG ∧ Submodule.span ℂ (S : Set V) = ⊤ ∧
      ∀ g : Γ, Set.BijOn (ψ (QuotientGroup.mk' N g)) S S := by
  apply invariant_lattice_of_forms (τ := ψ.comp (QuotientGroup.mk' N))
    (Period.split_of_finite_index _ H ordered)
  intro w
  obtain ⟨e,_,_,van⟩ := simple_conditions H gen N rels ord ψ rigid ordered w
  exact form_of_local_vanishing H gen w.act e.irr e.power van (data w)

theorem units_of_reductions {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : End ℂ W) (g : Γ) (a : W →ₗ[ℂ] V) (b : V →ₗ[ℂ] W)
    (split : Function.LeftInverse b a)
    (commute : ∀ x, ψ (QuotientGroup.mk' N g) (a x) = a (U x))
    {z : ℂ} (hz : U.HasEigenvalue z) :
    z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ z⁻¹ := by
  obtain ⟨S,fg,span,stable⟩ := lattice_of_reductions H gen N rels ord ψ rigid ordered data
  exact unit_of_section (τ := ψ.comp (QuotientGroup.mk' N)) U g ⟨S,fg,span,stable g⟩
    a b split commute hz

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Arithmetic rigidity for the trace-free direct image of a constituent

The cocycle comparison uses derived cohomology on the compactification.
The finite-field hypothesis `Reductions` is independent of the geometric
vanishing condition.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
open Atlas Geo Geo.SNC Geo.Derived Crossing Edge Edge.Based
set_option maxHeartbeats 1400000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 7100
set_option synthInstance.maxHeartbeats 175000

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    {I : Type*} {o : X} [Group.FG (FundamentalGroup X o)] {d : ℕ} {j : C(X,Y)}
    (A : Boundary j d) (U : Realize.Neighborhoods X)
    {s : Set (FundamentalGroup X o)} {r : ℕ} [NeZero r]
    (H : Subgroup (FundamentalGroup X o)) [H.Normal] [Finite (FundamentalGroup X o ⧸ H)]
    (gen : Subgroup.closure s = H) (τ : FundamentalGroup X o →* Module.End ℂ V)
    (B : Atlas.Charts X (V ≃ₗ[ℂ] V) I)

include gen U in
theorem form_of_derived (irr : Constituent.Extension.Irreducible τ)
    (power : ∀ t : s, τ (t.val^r) = 1)
    (rep : Changes.algebra B o = τ)
    (tor : ∀ P : Period ℂ (FundamentalGroup X o) (TraceFree ℂ V), P.T = Adjoint.adj τ →
      Cochain.cls P ∈ Cochain.localKernel P.T (axes (fun _ : s => 1) (meridian s)) →
      FiniteMeridians P A)
    (zero : Subsingleton (First (directImage (B.changeGroup (endZero ℂ V)) j)))
    (data : Reductions s r V) : Common.ProjectiveForm τ := by
  apply form_of_local_vanishing H gen τ irr power _ data
  let D := B.changeGroup (endZero ℂ V)
  have e : Changes.algebra D o = Adjoint.adj τ :=
    (trace_adjoint o B).trans (congrArg Adjoint.adj rep)
  rw [← e]
  exact kernel_of_derived A U D s (fun P lin => tor P (lin.trans e)) zero

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
