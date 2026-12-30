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
public import LeanK6.TensorNorms.SimultaneousBounds.Bends
public import LeanK6.InvariantTensors.Contractions.Unary
public import LeanK6.TensorNorms.Filtrations.ProjectiveTensor

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.SimpleWords.Simultaneous
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Ribbon LeanK6.IntegralTensors.Orbit
open scoped Kronecker TensorProduct

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ} {r : NormFamily b hb} (h : Simultaneous hs N r)
    {X Y U V W : Letter.{0} t (read b)}
local notation "K" => Local p

def Adapted (r : NormFamily b hb) (c : Color b hb) : Prop :=
  IsONB (ν p) (r c.u c.v) c.B

include h

theorem adapted_basis (u : Form b hb U) (v : Form b hb V) :
    ∃ A : Basis (Fin (finrank K (Maps U V))) K (Maps U V), Adapted r (color u v A) :=
  (h.norm u v).basis (local_balls p) (ν_surjective p)

theorem pair (u : Form b hb U) (v : Form b hb V) (g : Maps V U) (f : Maps U V) :
    r v u g + r u v f ≤ ν p (Matrix.trace (g.val * f.val)) := by
  obtain ⟨m,L,_,S,_⟩ := central_simples b hb hs
  let e := (Classical.choice (S.split U)).perfect (Classical.choice (S.split V)) S
  exact (h.central.gap u v e (fun _ _ => rfl)).evaluate (h.norm u v)
    (local_balls p) (ν_surjective p) g f

omit h in
def contraction (e : Maps V U ≃ₗ[K] Dual K (Maps U V)) :
    Maps U V ⊗[K] Maps V U ≃ₗ[K] Module.End K (Maps U V) :=
  (TensorProduct.comm K _ _).trans
    ((TensorProduct.congr e (LinearEquiv.refl K _)).trans (dualTensorHomEquiv K _ _))

omit h in
def inverseTensor (e : Maps V U ≃ₗ[K] Dual K (Maps U V)) : Maps U V ⊗[K] Maps V U :=
  (contraction e).symm LinearMap.id

omit h [DecidableEq ι] in
theorem inverseTensor_eq {I : Type*} [Fintype I] (A : Basis I K (Maps U V))
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V)) :
    inverseTensor e = ∑ i, A i ⊗ₜ[K] e.symm (A.coord i) := by
  apply (contraction e).injective
  rw [inverseTensor, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro f
  rw [map_sum, LinearMap.sum_apply, LinearMap.id_apply]
  simp only [contraction, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.refl_apply,
    dualTensorHomEquiv_tmul, Basis.coord_apply]
  exact (A.sum_repr f).symm

omit h [DecidableEq ι] in
theorem inverseTensor_coeff {I J : Type*} [Fintype I] (A : Basis I K (Maps U V))
    (B : Basis J K (Maps V U)) (e : Maps V U ≃ₗ[K] Dual K (Maps U V))
    (c : K) (i : I) (j : J) :
    (A.tensorProduct B).repr (c • inverseTensor e) (i,j) =
      c * B.repr (e.symm (A.coord i)) j := by
  classical
  rw [inverseTensor_eq A, map_smul, map_sum, smul_apply, sum_apply]
  simp only [Basis.tensorProduct_repr_tmul_apply, Basis.repr_self_apply, smul_eq_mul]
  simp

theorem inverse_tensor (u : Form b hb U) (v : Form b hb V)
    (e : Maps V U ≃ₗ[K] Dual K (Maps U V))
    (he : ∀ g f, e g f = Matrix.trace (g.val * f.val)) :
    0 ≤ projective (r u v) (r v u) ((N : K)^2 • inverseTensor e) := by
  obtain ⟨A,ha⟩ := h.adapted_basis u v
  have hA : IsONB (ν p) (r u v) A := ha
  apply ProjectiveBound.le
  refine ProjectiveBound.of_sum A (fun i => (N : K)^2 • e.symm (A.dualBasis i)) ?_ ?_
  · simp only [inverseTensor_eq A, Basis.coe_dualBasis, Finset.smul_sum, TensorProduct.tmul_smul]
  intro i
  have h' := (TraceMinimum.gap u v h.trace h.norm e he).upper (e.symm (A.dualBasis i))
  rw [e.apply_symm_apply, hA.dualBasis.unit] at h'
  rwa [hA.unit, zero_add, (h.norm v u).smul]

theorem operation {l m : List (Color b hb)}
    {a : WordIndex Color.d m → WordIndex Color.d l → K} (op : TensorContractions.Operation hs N l m a)
    (hl : ∀ c ∈ l, Adapted r c) (hm : ∀ c ∈ m, Adapted r c)
    (x : WordIndex Color.d m) (y : WordIndex Color.d l) :
    0 ≤ ν p (a x y) := by
  cases op with
  | @unary X Y U V a c u v F q i j A B =>
    have hA : IsONB (ν p) (r a c) A := hl (color a c A) (by simp)
    have hB : IsONB (ν p) (r u v) B := hm (color u v B) (by simp)
    exact (hA.unit _).symm.le.trans ((h.unary q _).trans (hB.coord _ _))
  | basic q =>
    cases q with
    | constant u v f hf hf' B =>
      have hB : IsONB (ν p) (r u v) B := hm (color u v B) (by simp)
      exact ((h.free hf').val hf).trans (hB.coord _ _)
    | comp u v w A B C =>
      have hA : IsONB (ν p) (r v w) A := hl (color v w A) (by simp)
      have hB : IsONB (ν p) (r u v) B := hl (color u v B) (by simp)
      have hC : IsONB (ν p) (r u w) C := hm (color u w C) (by simp)
      have h' := h.comp u v w (A (y 0)) (B (y 1))
      rw [hA.unit, hB.unit, add_zero] at h'
      exact h'.trans (hC.coord _ _)
    | tensor u v w z A B C =>
      have hA : IsONB (ν p) (r u v) A := hl (color u v A) (by simp)
      have hB : IsONB (ν p) (r w z) B := hl (color w z B) (by simp)
      have hC : IsONB (ν p) (r (u.tensor w) (v.tensor z)) C :=
        hm (color (u.tensor w) (v.tensor z) C) (by simp)
      have h' := h.tensor u v w z (A (y 0)) (B (y 1))
      rw [hA.unit, hB.unit, add_zero] at h'
      exact h'.trans (hC.coord _ _)
    | pair u v A B =>
      have hA : IsONB (ν p) (r u v) A := hl (color u v A) (by simp)
      have hB : IsONB (ν p) (r v u) B := hl (color v u B) (by simp)
      have h' := h.pair u v (B (y 1)) (A (y 0))
      rwa [hB.unit, hA.unit, add_zero] at h'
    | inverse u v A B e he =>
      have hA : IsONB (ν p) (r u v) A := hm (color u v A) (by simp)
      have hB : IsONB (ν p) (r v u) B := hm (color v u B) (by simp)
      have hi := (h.inverse_tensor u v e he).trans ((hA.tensor hB).coord _ (x 0,x 1))
      rwa [inverseTensor_coeff] at hi

theorem operations {I J : Type*} {C : I → Color b hb} {l m : J → List I}
    {a : Coefficient (fun i => (C i).d) l m → K} (op : TensorContractions.Operations hs N C l m a)
    (ha : ∀ i, Adapted r (C i)) (c : Coefficient (fun i => (C i).d) l m) :
    0 ≤ ν p (a c) := by
  rcases c with ⟨j,x,y⟩
  have aux (s : List I) : ∀ c ∈ s.map C, Adapted r c := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact ha i
  simpa only [ofMap_promote] using h.operation (op j) (aux _) (aux _)
    (promote Color.d C (m j) x) (promote Color.d C (l j) y)


end LeanK6.Divisibility.SimpleWords.Simultaneous
end
