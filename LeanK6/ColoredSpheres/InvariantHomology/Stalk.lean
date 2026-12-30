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

public import LeanK6.ColoredSpheres.DiskCokernel
public import LeanK6.ColoredSpheres.GradedAlgebras.DiskFinite
public import LeanK6.ColoredSpheres.InvariantHomology.Layer
public import LeanK6.ColoredSpheres.InvariantHomology.AtPrime

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 5100
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

namespace Divisibility.InvariantHomology
open Module Coalgebra HopfAlgebra TensorProduct
open LeanK6.GroundField LeanK6.PeriodMaps LeanK6.PeriodMaps.InvariantIntegral
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Bar LeanK6.ColoredSpheres.Braid
open LeanK6.ColoredSpheres.Braid.RibbonOperators LeanK6.PeriodMaps.Selection LeanK6.PeriodMaps.Unpack
universe u v
variable {k : Type u} {J : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} (e : J ≃ₐ[k] SplitAlg k d)
  (T : Crossing k J) (hs : Function.Involutive (antipode k (A:=J)))
local notation "D" => J ⊗[k] J
local notation "C" => diagonal e
local notation "𝓣" => T.doubled hs
local notation "B" => DiskAlg C 𝓣
local notation "χ" => diskAct C 𝓣

open LeanK6.TraceBounds.AntipodeTrace
section Fiber
variable {A : Type*} [Ring A] [Algebra k A] [Module.Finite k A]

/-- For the full-content connected fiber, the generators already give the
whole semisimple quotient. Its local radical layer would contain the regular module if nonzero,
so connectedness and nilpotence kill the radical itself. -/
theorem full_fiber [Nontrivial A] (ht : Function.Surjective (T.doubled hs).drinfeld)
    (ρ : (D) →ₐ[k] Module.End k A) (q : B →ₐ[k] A) (hq : Function.Surjective q)
    (he : Equivariant χ ρ q.toLinearMap) (hc : ScalarInvariants ρ)
    {x : B} (hx : q x ∉ Ring.jacobson A)
    (v : Fin n → ℕ) (hp : ∀ i, 0 < v i)
    (hw : ∀ t, scale C 𝓣 t x = weight t v • x) :
    IsSemisimpleRing A ∧ Function.Bijective (q.toLinearMap.comp (generators e T hs)) := by
  have : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  have : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  have hM := Channel.induced_mul ρ χ q hq he (disk_compat C 𝓣)
  have hB := Channel.induced_braided ρ 𝓣 χ q hq he (disk_braided C 𝓣)
  have hcurl : ρ (T.doubled hs).curl = 1 :=
    Conormal.curl_quotient q hq he (disk_curl C 𝓣 h₂ (diagonal_curl e T hs))
  have hU := Channel.induced_unit ρ χ q he (diskAct_one C 𝓣)
  let p := Ideal.Quotient.mkₐ k (Ring.jacobson A)
  have h0 (a : A) : p a = 0 ↔ a ∈ Ring.jacobson A := Ideal.Quotient.eq_zero_iff_mem
  have hp' : Function.Surjective p := Ideal.Quotient.mkₐ_surjective k _
  have : Module.Finite k (A ⧸ Ring.jacobson A) :=
    Module.Finite.of_surjective p.toLinearMap hp'
  obtain ⟨σ,H⟩ := Channel.induced ρ p hp' (fun g a ha =>
    (h0 _).mpr (LeanK6.Statements.lemma_3_2_1 ρ hM g ((h0 _).mp ha)))
  have hd : finrank k (D) = (finrank k J)^2 := by rw [Module.finrank_tensorProduct,← pow_two]
  -- Q embeds in the semisimple quotient, whose dimension is hence maximal
  have hQ : Function.Injective ((p.comp q).toLinearMap.comp (generators e T hs)) :=
    generators_inj e T hs σ (p.comp q) (fun g y => (congrArg p (he g y)).trans (H g (q y)))
      (not_congr (h0 (q x)) |>.mpr hx) v hp hw
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Nontrivial (A ⧸ Ring.jacobson A) := ⟨p (q x),0,fun heq => hx ((h0 _).mp heq)⟩
  have hker : RingHom.ker p.toRingHom = Ring.jacobson A := Ideal.Quotient.mkₐ_ker k _
  obtain ⟨E⟩ := exists_integral (K:=k) (H:=D)
  have mul := Channel.induced_mul σ ρ p hp' H hM
  have br := Channel.induced_braided σ 𝓣 ρ p hp' H hB
  have un := Channel.induced_unit σ ρ p H hU
  have sc := Channel.induced_scalars σ ρ p hp' H E.e E.eps E.left hc
  -- Compare dimensions for the connected étale algebra in Rep D.
  have Hc := ConnectedEtale.of_semisimple mul un br sc h₂
  have upper := (ConnectedEtale.rigidity.{u,v,_,u} Hc h₂ ht).1
  have lower := LinearMap.finrank_le_finrank_of_injective hQ
  have maximal : finrank k (D) ≤ (finrank k (A ⧸ Ring.jacobson A))^2 :=
    hd.trans_le (Nat.pow_le_pow_left lower _)
  have hdim : finrank k J = finrank k (A ⧸ Ring.jacobson A) :=
    le_antisymm lower ((Nat.pow_le_pow_iff_left two_ne_zero).mp (upper.trans_eq hd))
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hQ
  have semisimple : IsSemisimpleRing A := by
    apply semisimple_of_layer ρ hM h₂ hc
    rintro ⟨z,hz,hz'⟩
    rw [← hker] at hz'
    -- Locality and the regular summand give a nonzero class in (N/N²)ᴰ.
    have hloc := Conormal.local_of_curl p hp' H hM h₂ hcurl
    obtain ⟨y,hy,hy',hinv⟩ := Conormal.invariant_of_local p hp' H hM Hc h₂ ht maximal
      hloc ((h0 _).mpr hz) hz'
    rw [hker] at hy' hinv
    exact ⟨y,(h0 _).mp hy,hy',hinv⟩
  have hp_inj : Function.Injective p := by
    intro a b eq
    have hab := (h0 (a-b)).mp (by rw [map_sub,eq,sub_self])
    exact sub_eq_zero.mp ((IsSemisimpleRing.jacobson_eq_bot A).le hab)
  refine ⟨semisimple, Function.Injective.of_comp (f:=p) hQ, ?_⟩
  intro a
  obtain ⟨y,hy⟩ := onto (p a)
  exact ⟨y,hp_inj hy⟩
end Fiber

/-- Proposition 3.3 for the algebra of disk braid coinvariants. -/
theorem disk_finite
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) : Algebra.FiniteType k R ∧ Module.Finite R B := by
  have : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  have : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  exact apply_total_grading C 𝓣 R hinj hinv hall

/-- **Lemma 3.4.** Let m be a maximal ideal of R with a ⊄ m, R' = R_m, B' = B_m.
The generators induce an isomorphism R' ⊗ Q → B', r ⊗ x ↦ r x, of R'-modules,
and B' is separable over R'. -/
theorem lemma_3_4 (ht : Function.Surjective (T.doubled hs).drinfeld)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x)
    (m : Ideal R) [m.IsMaximal] (hm : ¬ full C 𝓣 R ≤ m) :
    Function.Bijective (Stalk.localGenerators (R:=R) (Localization.AtPrime m)
      (generators e T hs)) ∧
    Nonempty (SplitMul (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] B)) := by
  obtain ⟨hR,hB⟩ := Divisibility.InvariantHomology.disk_finite e T hs R hinj hinv hall
  have := hR
  have := hB
  have : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  have h₂ := Crossing.prod_involutive hs
  have : IsSemisimpleRing (D) := LeanK6.TraceBounds.semisimple_of_involutive h₂
  obtain ⟨a,⟨α,hp,hw⟩,ha⟩ : ∃ a, (∃ α : Fin n → ℕ, (∀ i, 0 < α i) ∧ scalarDegree C 𝓣 R α a) ∧
      a ∉ m := by
    by_contra h
    push Not at h
    exact hm (Ideal.span_le.mpr fun a ha => h a ha)
  obtain ⟨w,hε,hi⟩ := normalized_integral k (D)
  obtain ⟨l,hl⟩ := Stalk.projection χ (disk_compat C 𝓣) hinj hinv hall w hi
  have hl1 : l 1 = 1 := by
    apply hinj
    rw [hl,diskAct_one C 𝓣 _,hε,one_smul,map_one]
  obtain ⟨r,hr⟩ := Stalk.point (k:=k) m
  have : Module.Finite k (B ⧸ Stalk.vert B m) := Stalk.residual_finite m r hr
  have : Nontrivial (B ⧸ Stalk.vert B m) := Stalk.residual_nontrivial m r hr l hl1
  obtain ⟨σ,H⟩ := Stalk.residual_action m χ (disk_compat C 𝓣) hinv
  have hm' := Channel.induced_mul σ χ (Stalk.residue k B m) (Stalk.residue_onto m) H
    (disk_compat C 𝓣)
  have hp' : ∀ x : B, r (l x) • (1 : B ⧸ Stalk.vert B m) = σ w (Stalk.residue k B m x) := by
    intro x
    have h := Stalk.residue_smul m r hr (l x) (1:B)
    rw [Algebra.smul_def,mul_one,map_one,hl] at h
    exact h.symm.trans (H w x)
  have hc := scalars_of_projection σ w hε (Stalk.residue k B m) (Stalk.residue_onto m)
    (fun x => r (l x)) hp'
  obtain ⟨hF,hg⟩ := full_fiber e T hs ht σ (Stalk.residue k B m) (Stalk.residue_onto m)
    H hc (Stalk.residual_positive m r hr a ha) α hp hw
  have := hF
  have := Algebra.FiniteType.isNoetherianRing k R
  have h1 := reg_idempotent_ne_zero k (1 : B ⧸ Stalk.vert B m) one_ne_zero (one_mul _)
  refine Stalk.local_iso m r hr (Localization.AtPrime m) (Stalk.residue k B m) (generators e T hs)
    (Stalk.residue_onto m) (Stalk.residue_smul m r hr) (fun x => (Stalk.residue_zero m x).mp) l _
    (inv_ne_zero h1) ?_ hg
  intro y
  apply smul_left_injective k (one_ne_zero (α := B ⧸ Stalk.vert B m))
  exact (hp' y).trans (haar_formula σ hm' h₂ hc w hε hi _)

open scoped LeanK6.ColoredSpheres.Bar
set_option warn.classDefReducibility false
attribute [local instance low] coeffCommutes tensModule

/-- At every maximal ideal outside the zero locus of the full-content ideal, Lemma 3.4
gives a local basis and the section used to lift multiplication. -/
theorem insert_away (ht : Function.Surjective (T.doubled hs).drinfeld)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R B] [IsScalarTower k R B]
    (hinj : Function.Injective (algebraMap R B))
    (hinv : ∀ r : R, algebraMap R B r ∈ invSpace χ)
    (hall : ∀ x ∈ invSpace χ, ∃ r : R, algebraMap R B r = x) (l : ℕ) :
    SurjAway (full C 𝓣 R) (centralMap k R B l) := by
  have : Module.Finite k J := Module.Finite.of_basis (splitBasis e)
  intro m _ hm
  obtain ⟨bij,⟨σ⟩⟩ := lemma_3_4 e T hs ht R hinj hinv hall m hm
  let b := Algebra.TensorProduct.basis (Localization.AtPrime m) (Module.finBasis k J)
  let j : B →ₐ[R] (Localization.AtPrime m) ⊗[R] B := Algebra.TensorProduct.includeRight
  let _ : IsLocalizedModule m.primeCompl j.toLinearMap :=
    inferInstanceAs (IsLocalizedModule m.primeCompl (TensorProduct.mk R (Localization.AtPrime m) B 1))
  exact Outside.tor_surjective_via_bars k m.primeCompl j (b.map (LinearEquiv.ofBijective _ bij)) σ l

end Divisibility.InvariantHomology
