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
public import LeanK6.SphereIntegrality.Arithmetic.PrimeTo
public import LeanK6.SphereIntegrality.Arithmetic.NormalSubgroupRestriction
public import LeanK6.SphereIntegrality.Arithmetic.Exhaust

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A Frobenius lift need not preserve discrete meridians. Preservation
of conjugates of the closed procyclic inertia groups in both directions
already gives the ramification condition for any index. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Prof
variable {Γ : Type*} [Group Γ] (s : Set Γ) (A : MulAut (Completion Γ))

def Inertia : Prop :=
  ∀ t : s, ∃ (u : s) (h : Completion Γ),
    A (iota Γ t.val) ∈ closure (Set.range
      (fun n : ℤ => h * (iota Γ u.val)^n * h⁻¹))

theorem inertia_relations (c : Continuous A) (e : Inertia s A) (m : ℕ) :
    ∀ g ∈ relations s m, A g ∈ relations s m := by
  let T := Subgroup.normalClosure (Set.range fun t : s => iota Γ (t.val ^ m))
  let N := T.topologicalClosure.comap A.toMonoidHom
  have cl : IsClosed (N : Set (Completion Γ)) := T.isClosed_topologicalClosure.preimage c
  suffices T.topologicalClosure ≤ N from fun _ hg => this hg
  apply T.topologicalClosure_minimal _ cl
  letI : T.Normal := Subgroup.normalClosure_normal
  letI : T.topologicalClosure.Normal := Subgroup.is_normal_topologicalClosure T
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,h,hu⟩ := e t
  change A (iota Γ (t.val^m)) ∈ T.topologicalClosure
  rw [map_pow,map_pow]
  have cc : IsClosed {g : Completion Γ | g^m ∈ T.topologicalClosure} :=
    T.isClosed_topologicalClosure.preimage (continuous_id.pow m)
  apply closure_minimal _ cc hu
  rintro _ ⟨n,rfl⟩
  have eq (x : Completion Γ) (n : ℕ) : (h*x*h⁻¹)^n = h*x^n*h⁻¹ := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,ih]
      simp only [mul_assoc,inv_mul_cancel_left]
  change (h * (iota Γ u.val)^n * h⁻¹)^m ∈ T.topologicalClosure
  have uT : iota Γ (u.val^m) ∈ T := Subgroup.subset_normalClosure ⟨u,rfl⟩
  rw [eq,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,← map_pow]
  have ht : T.Normal := Subgroup.normalClosure_normal
  exact T.le_topologicalClosure (ht.conj_mem _ (T.zpow_mem uT n) h)

structure InertiaAction : Prop where
  cont : Continuous A
  inv : Continuous A.symm
  forward : Inertia s A
  backward : Inertia s A.symm

theorem InertiaAction.preserves (h : InertiaAction s A) (m : ℕ) : Preserves s m A := by
  refine ⟨h.cont,h.inv,fun g => ⟨?_,inertia_relations s A h.cont h.forward m g⟩⟩
  intro hg
  have f := inertia_relations s A.symm h.inv h.backward m (A g) hg
  rwa [MulEquiv.symm_apply_apply] at f

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A Frobenius splitting need not be chosen in advance. Exactness
of the geometric arithmetic sequence and a single compatible
Frobenius element give the continuous procyclic section by the
universal property of the profinite completion. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open Prof
variable {G Δ : Type*} [Group G] [Group Δ] [TopologicalSpace G] [TopologicalSpace Δ]
  [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [TotallyDisconnectedSpace Δ]

structure Sequence (G Δ : Type*) [Group G] [Group Δ] [TopologicalSpace G]
    [TopologicalSpace Δ] (A : MulAut G) where
  geo : G →* Δ
  deg : Δ →* Hat
  cg : Continuous geo
  cd : Continuous deg
  exact_range : geo.range = deg.ker
  frobenius : Δ
  degree : deg frobenius = oneStep
  frob : ∀ g, frobenius * geo g = geo (A g) * frobenius

namespace Sequence
variable {A : MulAut G} (S : Sequence G Δ A)

theorem split :
    ∃ T : Split G Δ A, T.geo = S.geo ∧ T.deg = S.deg ∧ T.sec oneStep = S.frobenius := by
  let f := zpowersHom Δ S.frobenius
  obtain ⟨R,cr,r⟩ := Prof.extend_closure f (isClosed_closure.isCompact)
  have e (n : Cyclic) : R (iota Cyclic n) = S.frobenius ^ n.toAdd :=
    DFunLike.congr_fun r n
  have q : R oneStep = S.frobenius := by
    rw [oneStep,e]
    exact zpow_one _
  have b (z : Hat) : S.deg (R z) = z := by
    refine (dense Cyclic).induction_on z (isClosed_eq (S.cd.comp cr) continuous_id) ?_
    intro n
    change S.deg (R (iota Cyclic n)) = iota Cyclic n
    have en : (Multiplicative.ofAdd (1 : ℤ)) ^ n.toAdd = n := by
      apply Multiplicative.toAdd.injective
      change n.toAdd • (1 : ℤ) = n.toAdd
      simp
    rw [e,map_zpow,S.degree,oneStep,← map_zpow,en]
  have rev (x : G) : S.deg (S.geo x) = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [← S.exact_range]
    exact ⟨x,rfl⟩
  have onto (d : Δ) : ∃ g, S.geo g * R (S.deg d) = d := by
    have t : d * (R (S.deg d))⁻¹ ∈ S.geo.range := by
      rw [S.exact_range,MonoidHom.mem_ker,map_mul,map_inv,b,mul_inv_cancel]
    obtain ⟨g,h⟩ := t
    exact ⟨g,by rw [h,inv_mul_cancel_right]⟩
  exact ⟨⟨S.geo,R,S.deg,rev,b,onto,S.cg,cr,fun g => by rw [q]; exact S.frob g⟩,rfl,rfl,q⟩

end Sequence
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
The arithmetic hypotheses are good reduction with a Frobenius lift,
compatibility at closed points and ramified curve stalks, purity, and
the two cohomological comparisons. These data determine the auxiliary
and arithmetic representations.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

open Module Prof Constituent Constituent.Extension Adjoint
variable {Γ : Type} [Group Γ] (s : Set Γ) (m : ℕ)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
  (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l)

def AtFiber (D : GoodFiber s m) : Prop :=
  ∀ F : collection s m V → D.Δ →* End ℂ V,
    (∀ x, Lisse φ (F x) ∧ (Set.range (detChar (F x))).Finite ∧
      Irreducible ((F x).comp D.δ) ∧ ∀ t : s, F x (D.δ (t.val^m)) = 1) →
    ∃ θ : collection s m V → D.Δ →* End ℂ V,
      (∀ x, Lisse σ (θ x)) ∧
      (∀ x, Irreducible (θ x)) ∧
      D.Compatible F θ ∧ D.SameHZero F θ ∧ D.Comparison F ∧ D.Comparison θ

def GoodPlaces : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime]
    (σ : ℂ ≃+* PadicAlgCl p) (φ : ℂ ≃+* PadicAlgCl l), p < l →
    ∀ N : ℕ, ∃ r : ℕ, r.Prime ∧ N < r ∧
    ∃ A : MulAut (Completion Γ), InertiaAction s A ∧
    ∀ n : ℕ, 0 < n → ∃ (D : GoodFiber s m) (_ : T2Space D.Δ) (_ : TotallyDisconnectedSpace D.Δ)
      (S : Sequence (Completion Γ) D.Δ (A^n)),
      S.geo.comp (iota Γ) = D.δ ∧ D.G = S.deg.ker ∧ PrimeTo r S.geo ∧ AtFiber s m V σ φ D

theorem transport_of_good [Monoid.FG Γ] [Nontrivial V] (hm : 0 < m)
    (good : GoodPlaces s m V) : Transport s m V := by
  intro p hp σ det
  letI : Finite (collection s m V) := finite_collection s m V hm
  let τ := select s m V
  have et : ∀ x, Eligible s m (τ x) := select_eligible s m V
  obtain ⟨l,lp,hl,haux⟩ := auxiliary s m hm τ et p
  letI : Fact l.Prime := hl
  obtain ⟨φ,ρ,hr⟩ := haux
  obtain ⟨N,hN⟩ := factors_family φ ρ (fun x => (hr x).1)
  obtain ⟨r,pr,large,A,act,fib⟩ := good p l σ φ lp (max N l)
  letI : Fact r.Prime := ⟨pr⟩
  obtain ⟨n,hn,des⟩ := descend_family φ s m hm τ et det ρ hr A (act.preserves s A m)
  obtain ⟨D,hD,hTD,X,e,eg,sp,hF⟩ := fib n hn
  letI : T2Space D.Δ := hD
  letI : TotallyDisconnectedSpace D.Δ := hTD
  letI : D.G.Normal := by rw [eg]; infer_instance
  obtain ⟨S,es,_,_⟩ := X.split
  obtain ⟨F,h⟩ := des D S (es.symm ▸ e) (by
    rw [es]; exact hN r (lt_of_le_of_lt (le_max_left _ _) large) _ X.geo sp)
  obtain ⟨θ,ct,st,mt,zt,lt,rt⟩ := hF F (by
    intro x
    refine ⟨(h x).1,(h x).2.2,?_,?_⟩
    · rw [(h x).2.1]; exact (et x).irr
    · intro t; rw [← MonoidHom.comp_apply,(h x).2.1]; exact (et x).power t)
  exact ⟨⟨D,F,θ,fun x => (h x).2.1,ct,
    fun x => NormalSubgroupRestriction.restrict (θ x) D.G (st x),mt,zt,lt,rt⟩⟩

end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
