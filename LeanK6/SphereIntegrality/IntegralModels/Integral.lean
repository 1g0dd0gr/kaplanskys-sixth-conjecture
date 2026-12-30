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

public import LeanK6.SphereIntegrality.IntegralModels.Descend
public import LeanK6.SphereIntegrality.PeriodicWeights.Weighted
public import Mathlib.Analysis.Normed.Algebra.Basic
public import LeanK6.SphereIntegrality.Arithmetic.Exhaustion
public import LeanK6.SphereIntegrality.Arithmetic.AdelicLattice
public import LeanK6.SphereIntegrality.Arithmetic.BoundedExtension

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Module Filter Topology
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.LocalSystems
open LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic LeanK6.SphereModel
open LeanK6.PeriodMaps.Puncture.Arithmetic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6600
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false

variable {Γ : Type} [Group Γ] {n : ℕ} {t : Set Γ} {r : ℕ}
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def HasTilts (A : Γ →* Matrix (Fin n) (Fin n) K) (t : Set Γ) : Prop :=
  ∃ (F : Approximation (Series.detector K) (atTop : Filter ℕ) A t) (θ : ℕ → ℝ),
    Tendsto θ atTop (𝓝 0) ∧ ∀ g, ∃ C : ℝ, ∀ᶠ i in atTop,
      Weight (θ i * C) (F.Y g i).trace

theorem HasTilts.unit [Group.FG Γ] {A : Γ →* Matrix (Fin n) (Fin n) K}
    (h : HasTilts A t) (rigid : MatrixRigid A t) (g : Γ) : ‖(A g).trace‖ ≤ 1 := by
  obtain ⟨F,θ,hθ,hg⟩ := h
  obtain ⟨C,hC⟩ := hg g
  exact F.bounded_trace rigid g (fun i => θ i * C) (by simpa using hθ.mul_const C) hC

omit [IsUltrametricDist K] in
def LocalConditions (A : Γ →* Matrix (Fin n) (Fin n) K) (t : Set Γ) (r : ℕ) : Prop :=
  Submodule.span K (Set.range A) = ⊤ ∧ (∀ g, ‖(A g).det‖ = 1) ∧
    (∀ g ∈ t, A (g^r) = 1)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Γ →* End ℂ V)

def inBasis (b : Basis (Fin n) ℂ V) : Γ →* Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp τ

omit [FiniteDimensional ℂ V] in
theorem inBasis_rigid (b : Basis (Fin n) ℂ V) (h : TorsionRigid τ t) :
    MatrixRigid (inBasis τ b) t := by
  intro z dz hz
  let m := LinearMap.toMatrixAlgEquiv b
  have e (g : Γ) : m.symm (inBasis τ b g) = τ g := m.symm_apply_apply _
  have d : Differential τ (fun g => m.symm (z g)) := by
    intro g k
    beta_reduce
    rw [dz,map_add,map_mul,map_mul,e,e]
  obtain ⟨X,hX⟩ := h _ d (by
    intro g hg
    obtain ⟨i,hi,hz'⟩ := hz g hg
    exact ⟨i,hi,by rw [hz', map_zero]⟩)
  refine ⟨m X, fun g => ?_⟩
  have eq := congrArg m (hX g)
  rw [AlgEquiv.apply_symm_apply,map_sub,map_mul,map_mul] at eq
  exact eq

theorem inBasis_full [Nontrivial V] (b : Basis (Fin n) ℂ V)
    (irr : Constituent.Extension.Irreducible τ) :
    Submodule.span ℂ (Set.range (inBasis τ b)) = ⊤ :=
  map_full τ _ (LinearMap.toMatrixAlgEquiv b).toLinearEquiv (fun _ => rfl)
    (Bridge.TraceMatrices.spans_all τ irr)

omit [IsUltrametricDist K] in
theorem local_conditions [Nontrivial V] (b : Basis (Fin n) ℂ V)
    (h : Eligible t r τ) (fin : (Set.range (Adjoint.detChar τ)).Finite)
    (A : Γ →* Matrix (Fin n) (Fin n) K) (f : K →+* ℂ)
    (eq : ∀ g, (A g).map f = inBasis τ b g) :
    LocalConditions A t r ∧ MatrixRigid A t := by
  refine ⟨⟨descend_full f A _ eq (inBasis_full τ b h.irr), ?_, ?_⟩,
    descend_rigid f A _ eq (inBasis_rigid τ b h.rigid)⟩
  · intro g
    have : Finite (Adjoint.detChar τ).range := Set.finite_coe_iff.mpr fin
    let g' := (Adjoint.detChar τ).rangeRestrict g
    obtain ⟨d,hd,he⟩ := (isOfFinOrder_of_finite g').exists_pow_eq_one
    have ep : LinearMap.det (τ g) ^ d = 1 :=
      congrArg (fun x : (Adjoint.detChar τ).range => (x.val : ℂ)) he
    have a : (A g).det ^ d = 1 := by
      apply f.injective
      rw [map_pow,RingHom.map_det,RingHom.mapMatrix_apply,eq,map_one]
      change (LinearMap.toMatrix b b (τ g)).det ^ d = 1
      rw [LinearMap.det_toMatrix,ep]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').mp
      (by rw [← norm_pow,a,norm_one])
  · intro g hg
    apply Matrix.map_injective f.injective
    change (A (g^r)).map f = Matrix.map (1 : Matrix (Fin n) (Fin n) K) f
    rw [eq, Matrix.map_one f (map_zero _) (map_one _)]
    change (LinearMap.toMatrixAlgEquiv b) (τ (g^r)) = 1
    rw [h.power ⟨g,hg⟩,map_one]

section Padic
variable {p : ℕ} [Fact p.Prime]

theorem at_place [Group.FG Γ] (B : Γ →* Matrix (Fin n) (Fin n) ℂ)
    (σ : ℂ ≃+* PadicAlgCl p) (g : Γ)
    (bound : ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [ProperSpace L]
      [CharZero L] (A : Γ →* Matrix (Fin n) (Fin n) L) (f : L →+* ℂ),
      (∀ h, (A h).map f = B h) → ‖(A g).trace‖ ≤ 1) :
    ‖σ (B g).trace‖ ≤ 1 := by
  let : Monoid.FG Γ := Group.fg_iff_monoid_fg.mp inferInstance
  let U := σ.toRingHom.mapMatrix.toMonoidHom.comp B
  obtain ⟨L,d,mem⟩ := finite_coefficients U
  let : NormedAlgebra ℚ_[p] (PadicAlgCl p) :=
    ⟨fun r x => by rw [Algebra.smul_def,norm_mul,PadicAlgCl.norm_extends]⟩
  let : NormedSpace ℚ_[p] L :=
    { (inferInstance : Module ℚ_[p] L) with
      norm_smul_le := fun a b => norm_smul_le a (b : PadicAlgCl p) }
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  have : IsUltrametricDist L :=
    ⟨fun a b c => IsUltrametricDist.dist_triangle_max (a : PadicAlgCl p) b c⟩
  let φ := algebraMap L (PadicAlgCl p)
  let W (w : Γ) := Matrix.of fun i j => (⟨U w i j,mem w i j⟩ : L)
  have emb (w : Γ) : (W w).map φ = U w := rfl
  let A : Γ →* Matrix (Fin n) (Fin n) L := {
    toFun := W
    map_one' := Matrix.map_injective φ.injective (by
      change (W 1).map φ = Matrix.map (1 : Matrix (Fin n) (Fin n) L) φ
      rw [emb,map_one,Matrix.map_one _ (map_zero _) (map_one _)])
    map_mul' := fun x y => Matrix.map_injective φ.injective (by
      change (W (x*y)).map φ = (W x * W y).map φ
      rw [Matrix.map_mul,emb,emb,emb,map_mul]) }
  let f := σ.symm.toRingHom.comp φ
  have eq (w : Γ) : (A w).map f = B w := by
    ext i j
    change σ.symm (σ (B w i j)) = _
    rw [RingEquiv.symm_apply_apply]
  have s : σ (B g).trace = φ (A g).trace := by
    rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace]
    exact congrArg Matrix.trace (emb g).symm
  rw [s]
  exact bound L A f eq

end Padic

theorem projective_of_tilts [Group.FG Γ] [Nontrivial V]
    (h : Eligible t r τ) (fin : (Set.range (Adjoint.detChar τ)).Finite)
    (input : ∀ (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
      [ProperSpace L] [CharZero L] (A : Γ →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) L),
      LocalConditions A t r → HasTilts A t) : Common.ProjectiveForm τ := by
  let b := finBasis ℂ V
  apply projective_of_integral_traces τ h.irr
  intro g
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  apply integral_of_padic Cardinal.mk_complex
  intro p hp σ
  apply at_place (inBasis τ b) σ g
  intro L _ _ _ _ A f eq
  obtain ⟨c,d⟩ := local_conditions τ b h fin A f eq
  exact (input L A c).unit d g

end SphereIntegrality
end
