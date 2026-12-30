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

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import LeanK6.Rigidity.PeriodMaps.Boundary
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public section

/-!
# Two finite-index arguments for the colored mapping class group (§4.6)

Averaging a compatible projection over cosets gives semisimplicity. A uniform exponent
for determinant characters is obtained independently of the number of conjugate
twists.
-/
noncomputable section
namespace LeanK6.PeriodMaps

variable {K G E : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]

/-- A uniform exponent on the generators of an ordered subgroup gives the same exponent on
the determinant character even when the operators do not commute. -/
theorem finite_character (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)]
    (χ : G →* Kˣ) (s : Set G) (gen : Subgroup.closure s = H)
    (r : ℕ) (hr : r ≠ 0) (tors : ∀ t ∈ s, χ t ^ r = 1) :
    (Set.range χ).Finite := by
  have ht (g : G) (hg : g ∈ Subgroup.closure s) : χ g ^ r = 1 := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact tors x hx
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, mul_pow, hx, hy, one_mul]
    | inv x _ hx => rw [map_inv, inv_pow, hx, inv_one]
  have h : H.index * r ≠ 0 := mul_ne_zero (Subgroup.index_ne_zero_of_finite (H := H)) hr
  letI : NeZero (H.index * r) := ⟨h⟩
  apply (Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity (H.index * r) K))).subset
  rintro _ ⟨g,rfl⟩
  change χ g ∈ rootsOfUnity (H.index * r) K
  rw [mem_rootsOfUnity, pow_mul, ← map_pow]
  exact ht _ (by rw [gen]; exact H.pow_index_mem g)

/-- Commuting local monodromies of finite order have finite *joint*
image. The individual exponents need not be equal. -/
theorem finite_crossing (s : Set G) (hs : s.Finite)
    (pair : ∀ a ∈ s, ∀ b ∈ s, a*b = b*a)
    (tors : ∀ a ∈ s, IsOfFinOrder a) : (Subgroup.closure s : Set G).Finite := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    have ha := tors a (Set.mem_insert a s)
    have fin : (Subgroup.zpowers a : Set G).Finite := by
      apply ((Finset.range (orderOf a)).image (fun n => a ^ n)).finite_toSet.subset
      exact fun _ h => ha.mem_zpowers_iff_mem_range_orderOf.mp h
    have ci := Set.subset_insert a s
    have rest := ih (fun x hx y hy => pair x (ci hx) y (ci hy)) (fun x hx => tors x (ci hx))
    have comm (x : G) (hx : x ∈ Subgroup.closure s) (y : G) (hy : y ∈ Subgroup.zpowers a) :
        Commute x y := by
      obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      apply Commute.zpow_right
      have hc : Subgroup.closure s ≤ Subgroup.centralizer {a} := by
        apply (Subgroup.closure_le _).mpr
        intro b hb
        apply Subgroup.mem_centralizer_iff.mpr
        rintro z hz
        rw [Set.mem_singleton_iff] at hz
        subst z
        exact pair a (Set.mem_insert a s) b (ci hb)
      exact (Subgroup.mem_centralizer_iff.mp (hc hx) a (Set.mem_singleton a)).symm
    apply (fin.image2 (· * ·) rest).subset
    intro g hg
    change g ∈ Subgroup.closure (insert a s) at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases (Set.mem_insert_iff.mp hx) with rfl|h
      · exact ⟨_,Subgroup.mem_zpowers _,1,(Subgroup.closure s).one_mem,mul_one _⟩
      · exact ⟨1,(Subgroup.zpowers _).one_mem,x,Subgroup.subset_closure h,one_mul _⟩
    | one => exact ⟨1,(Subgroup.zpowers _).one_mem,1,(Subgroup.closure s).one_mem,mul_one _⟩
    | mul x y _ _ ix iy =>
      obtain ⟨u,hu,v,hv,rfl⟩ := ix
      obtain ⟨r,hr,w,hw,rfl⟩ := iy
      exact ⟨u*r,(Subgroup.zpowers _).mul_mem hu hr,v*w,(Subgroup.closure s).mul_mem hv hw,
        ((comm v hv r hr).mul_mul_mul_comm u w).symm⟩
    | inv x _ ix =>
      obtain ⟨u,hu,v,hv,rfl⟩ := ix
      refine ⟨u⁻¹,(Subgroup.zpowers _).inv_mem hu,v⁻¹,(Subgroup.closure s).inv_mem hv,?_⟩
      change u⁻¹ * v⁻¹ = (u*v)⁻¹
      rw [← mul_inv_rev, (comm v hv u hu).eq]

/-- After finite base change a local loop lies in the subgroup generated
by commuting node twists and marking rotations. -/
theorem finite_local_lift (s : Set G) (hs : s.Finite)
    (pair : ∀ a ∈ s, ∀ b ∈ s, a*b = b*a)
    (tors : ∀ a ∈ s, IsOfFinOrder a)
    (x : G) (m : ℕ) (hm : m ≠ 0) (lift : x ^ m ∈ Subgroup.closure s) :
    IsOfFinOrder x := by
  letI : Finite (Subgroup.closure s) := Set.finite_coe_iff.mpr (finite_crossing s hs pair tors)
  apply IsOfFinOrder.of_pow _ hm
  obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (isOfFinOrder_of_finite (⟨_,lift⟩ : Subgroup.closure s))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,congrArg Subtype.val h⟩

namespace Period

/-- Conjugating an equivariant projection by an element of its symmetry
subgroup leaves the projection unchanged. -/
theorem commute_projection (W U : Submodule K E) (hc : IsCompl W U)
    (T : Module.End K E) (w : ∀ x ∈ W, T x ∈ W) (u : ∀ x ∈ U, T x ∈ U) :
    T * (Submodule.projection _ _ hc) = (Submodule.projection _ _ hc) * T := by
  let π := Submodule.projection _ _ hc
  have left (x : E) (hx : x ∈ W) : π x = x :=
    Submodule.projection_apply_left hc ⟨x,hx⟩
  have right (x : E) (hx : x ∈ U) : π x = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).mpr hx
  apply LinearMap.ext
  intro z
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ W ⊔ U by rw [hc.sup_eq_top]; exact Submodule.mem_top)
  change T (π (a+b)) = π (T (a+b))
  rw [map_add, left a ha, right b hb, add_zero, map_add, map_add,
    left _ (w a ha), right _ (u b hb), add_zero]

/-- Semisimplicity for the colored group follows by averaging over cosets of a subgroup of
finite index. -/
theorem split_of_finite_index [CharZero K] (p : Period K G E)
    (H : Subgroup G) [Finite (G ⧸ H)]
    (semi : (p.pull H.subtype).SplitAction) : p.SplitAction := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  intro W hW
  obtain ⟨U,hc,hU⟩ := semi W (fun a => hW a)
  let π := Submodule.projection _ _ hc
  have commute (g : G) (hg : g ∈ H) : p.T g * π = π * p.T g :=
    commute_projection W U hc (p.T g) (hW g) (hU ⟨g,hg⟩)
  choose rep hrep using (show Function.Surjective (QuotientGroup.mk : G → G ⧸ H)
    from QuotientGroup.mk_surjective)
  let P : G ⧸ H → Module.End K E := fun i => p.T (rep i) * π * p.T (rep i)⁻¹
  have repr (g : G) : P ↑g = p.T g * π * p.T g⁻¹ := by
    let a := rep (g : G ⧸ H)
    have ha : g⁻¹ * a ∈ H := QuotientGroup.eq.mp (hrep (g : G ⧸ H)).symm
    have e := congrArg (fun t => p.T g * t * p.T a⁻¹) (commute _ ha)
    simp only [← mul_assoc] at e
    rw [← map_mul, mul_inv_cancel_left, mul_assoc (p.T g * π), ← map_mul,
      mul_inv_cancel_right] at e
    exact e
  have perm (g : G) (i : G ⧸ H) : P (g • i) * p.T g = p.T g * P i := by
    induction i using QuotientGroup.induction_on with
    | _ a =>
      change P ↑(g*a) * p.T g = p.T g * P ↑a
      rw [repr, repr, mul_assoc, ← map_mul, mul_inv_rev, inv_mul_cancel_right,
        map_mul]
      simp only [mul_assoc]
  let m : K := Fintype.card (G ⧸ H)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Q : Module.End K E := m⁻¹ • ∑ i, P i
  have natural (g : G) : Q * p.T g = p.T g * Q := by
    have eq : ∑ i, P (g • i) = ∑ i, P i :=
      Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) P
    unfold Q
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    calc
      _ = (∑ i, P (g • i)) * p.T g := by rw [eq]
      _ = _ := by rw [Finset.sum_mul, Finset.mul_sum]; simp only [perm]
  have mem (x : E) : Q x ∈ W := by
    rw [show Q = m⁻¹ • ∑ i, P i from rfl, LinearMap.smul_apply, LinearMap.sum_apply]
    apply W.smul_mem
    apply W.sum_mem
    intro i _
    exact hW _ _ (Submodule.projection_apply_mem hc _)
  let f := Q.codRestrict W mem
  have idW (x : W) : f x = x := by
    apply Subtype.ext
    change Q x = (x : E)
    have fixed (i : G ⧸ H) : P i x = x := by
      have hx := hW (rep i)⁻¹ _ x.property
      change p.T (rep i) (π (p.T (rep i)⁻¹ x)) = x
      rw [show π (p.T (rep i)⁻¹ x) = p.T (rep i)⁻¹ x from
        Submodule.projection_apply_left hc ⟨_,hx⟩, ← mul_apply_eq_comp,
        ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, fixed, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
    exact inv_smul_smul₀ hm (x : E)
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj idW, ?_⟩
  intro g x hx
  have h : Q x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change Q (p.T g x) = 0
  rw [← mul_apply_eq_comp, natural, mul_apply_eq_comp, h, map_zero]

end Period
end LeanK6.PeriodMaps
