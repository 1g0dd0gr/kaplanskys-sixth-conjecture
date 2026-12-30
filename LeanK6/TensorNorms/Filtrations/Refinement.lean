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

public import LeanK6.TensorNorms.Filtrations.Stages

@[expose] public section

/-!
# The flag choices that continue to the next step

On each distinguished summand the two orders have the same restriction and the same
quotient. Retain the larger value on each mixed component. For each of these four
choices the path records tensor subquotients and the action on the unused factors.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)} {E F : Type}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {s : V → WithTop ℝ} {r : W → WithTop ℝ} {a : V ⊗[K] W → WithTop ℝ}
    (balls : ScalarBalls w) (full : Function.Surjective w)

def Comes (S : Stage w E F) (p : Packet w) : Prop :=
  ∃ T, S.Path T ∧ T.packet balls full = p

def sides (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) : Stage w E F :=
  ⟨V,W,s,r,a,hs,hr,ha,A,B⟩

section TwoOrders
variable {D Y : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup Y] [Module K Y] {e : D → WithTop ℝ} {old new : Y → WithTop ℝ}

def Chargeable (P : Submodule K V) (Q : Submodule K W) (a : V ⊗[K] W → WithTop ℝ)
    (w : AddValuation K (WithTop ℝ)) (z : ℝ) : Prop :=
  ∀ {D Y : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup Y] [Module K Y] {e : D → WithTop ℝ} {old new : Y → WithTop ℝ}
    (h : D →ₗ[K] V ⊗[K] W)
    (hz : ∀ x, outR Q (V ⧸ P) (outL P W (h x)) = 0)
    (hi : Function.Injective ((outL P W).comp h))
    (he : IsNorm w e) (hin : Gain 0 e a h)
    (p : D →ₗ[K] Y) (ho : IsQuotient p e old)
    (hn : IsQuotient (p.comp (contract (outL P W) h (subR Q V)))
        (a ∘ insertImage (outL P W) h (subR Q V)) new), IsCell w old new z

theorem swap_paths (P : Submodule K V) (Q : Submodule K W)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) (hP : A.Stable P) (hQ : B.Stable Q) :
    ∃ M : Swap w (space balls full hs hr ha),
      (∀ U ∈ M.targets, Comes balls full (sides hs hr ha A B) U) ∧
      Chargeable P Q a w M.theta := by
  obtain ⟨r',b,d,hr',hq,hb,hbq,hd,hdq⟩ := quotient_paths P Q balls full hs hr ha
  obtain ⟨s',hs',hps⟩ := hs.quotient balls full _ P.mkQ_surjective
  obtain ⟨x,hx,hxq⟩ := ha.quotient balls full _ (surjectiveL (W := W) P balls full hs)
  obtain ⟨y,hy,hyq⟩ := hd.quotient balls full _ (surjectiveL (W := W ⧸ Q) P balls full hs)

  obtain ⟨newQ,first,second,opposite⟩ :=
    grid P Q balls full hs hr ha hr' hq hb hbq hd hdq hs' hps hx hxq hy hyq
  let H := sides hs hr ha A B
  let left := H.restrictL P hP balls full
  let both := left.restrictR Q hQ balls full
  let right := H.outRight Q hQ hr' hd
  let fresh := right.restrictL P hP balls full
  let leftOut := H.outLeft P hP hs' hx
  let rest := leftOut.restrictR Q hQ balls full
  let outside := leftOut.outRight Q hQ hr' hy
  let M : Swap w (space balls full hs hr ha) := {
    original := space balls full (hs.restrict P) hr' hb
    replacement := fresh.packet balls full
    both := both.packet balls full
    outside := outside.packet balls full
    oldQ := rest.packet balls full
    newQ := newQ
    first := first
    second := second
    opposite := opposite
    aligned := aligned balls full (hs.restrict P) hr' hb (restrictL P balls full hs hd)
    increase := swap_increase P Q balls full hs hr hr' hb hbq hd hdq
  }
  refine ⟨M,?_,?_⟩
  rotate_left
  · intro D Y _ _ _ _ _ e old new h hz hi he hin p ho hn
    exact cell_zero P Q balls full hs hr ha hr' hb hbq hd hdq h hz hi he hin p ho hn
  intro U hU
  change U ∈ ({both.packet balls full} + {fresh.packet balls full}) +
    ({rest.packet balls full} + {outside.packet balls full}) at hU
  simp only [Multiset.mem_add,Multiset.mem_singleton] at hU
  rcases hU with (rfl | rfl) | (rfl | rfl)
  · exact ⟨both,(H.takeL P hP balls full).trans (left.takeR Q hQ balls full),rfl⟩
  · exact ⟨fresh,(H.outR_path Q hQ hr' hd hq hdq).trans (right.takeL P hP balls full),rfl⟩
  · exact ⟨rest,(H.outL_path P hP hs' hx hps hxq).trans (leftOut.takeR Q hQ balls full),rfl⟩
  · have hout := interchange_quotient P Q hxq hdq hyq
    exact ⟨outside,(H.outL_path P hP hs' hx hps hxq).trans (leftOut.outR_path Q hQ hr' hy hq hout),rfl⟩

theorem exchange_paths (P : Submodule K V) (Q : Submodule K W)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) (hP : A.Stable P) (hQ : B.Stable Q)
    (h : D →ₗ[K] V ⊗[K] W)
    (hz : ∀ x, outR Q (V ⧸ P) (outL P W (h x)) = 0)
    (hi : Function.Injective ((outL P W).comp h))
    (he : IsNorm w e) (hin : Gain 0 e a h)
    (p : D →ₗ[K] Y) (ho : IsQuotient p e old)
    (hn : IsQuotient (p.comp (contract (outL P W) h (subR Q V)))
        (a ∘ insertImage (outL P W) h (subR Q V)) new) :
    ∃ M : Exchange w old new (space balls full hs hr ha),
      ∀ U ∈ M.targets, Comes balls full (sides hs hr ha A B) U := by
  obtain ⟨M,hM,hc⟩ := swap_paths balls full P Q hs hr ha A B hP hQ
  exact ⟨⟨M,hc h hz hi he hin p ho hn⟩,hM⟩

end TwoOrders

section Many
variable {I : Type} [Fintype I] {U : I → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]

theorem xi_paths (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) (D : ∀ i, Slot K F (U i))
    (j : ∀ i, U i →ₗ[K] W) (inj : ∀ i, Function.Injective (j i))
    (nat : ∀ i m x, B.op m (j i x) = j i ((D i).op m x))
    (e : I → W →ₗ[K] W)
    (gain : ∀ i x, a x ≤ a (TensorProduct.map LinearMap.id (e i) x))
    (gain' : ∀ i x, r x ≤ r (e i x))
    (fix : ∀ i x, e i (j i x) = j i x)
    (orth : ∀ i k, k ≠ i → ∀ x, e i (j k x) = 0) :
    let H := sides hs hr ha A B
    let N := fun i => sides hs (hr.pullback (j i) (inj i))
      (ha.pullback _ (Xi.right_injective (j i) (inj i))) A (D i)
    (∀ i, H.Path (N i)) ∧ ∃ rest,
      Packet.Refines (H.packet balls full)
        (Finset.univ.val.map (fun i => (N i).packet balls full) + rest) ∧
      ∀ U ∈ rest, 0 < U.rank → Comes balls full H U := by
  intro H N
  have hQ : B.Stable (Xi.active j) := fun m =>
    Xi.invariant j (B.op m) (fun i => (D i).op m) (fun i => nat i m)
  obtain ⟨r',hr',hqr⟩ := hr.quotient balls full _ (Xi.active j).mkQ_surjective
  obtain ⟨a',ha',hqa⟩ := ha.quotient balls full _
    (surjectiveR (V := V) (Xi.active j) balls full hr)
  obtain ⟨Z,hz,href⟩ := Xi.residual j balls full hs hr ha inj e gain gain' fix orth
    hr' ha' hqr hqa
  refine ⟨?_,_,href,?_⟩
  · intro i
    let k : Stage.Arrow (N i) H := ⟨LinearMap.id,j i,fun _ _ => rfl,nat i⟩
    exact .pull (.here _) k (Xi.right_injective (j i) (inj i)) rfl rfl rfl
  · intro U hU hpos
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hU
    rcases hU with rfl|rfl
    · exact (hpos.ne hz.symm).elim
    · exact ⟨_, H.outR_path _ hQ hr' ha' hqr hqa,rfl⟩

end Many

variable {L R P B : Type} [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    (q : Matrix B P K)

omit [DecidableEq P] [Fintype B] [DecidableEq B] in
theorem ker_stable (A : Slot K E L) :
    (A.addRight (P → K)).Stable (Coev.k q.mulVecLin L) := by
  intro m x hx
  rw [Coev.k,LinearMap.mem_ker] at hx ⊢
  have h := congrArg (TensorProduct.map (A.op m) (LinearMap.id (M := B → K))) hx
  change TensorProduct.map LinearMap.id q.mulVecLin
    (TensorProduct.map (A.op m) LinearMap.id x) = 0
  simpa only [Coev.left,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id,map_zero] using h

theorem image_stable (D : Slot K F R) :
    (D.addLeft (P → K)).Stable (Factors.S q R) := by
  rintro m _ ⟨x,rfl⟩
  refine ⟨TensorProduct.map LinearMap.id (D.op m) x,?_⟩
  change _ = TensorProduct.map LinearMap.id (D.op m) _
  simp only [Coev.right,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]



namespace Xi

/-- Each Xʲ is a summand and contains the active Tʲ. The chosen
right-hand filtration restricts to the given one on the active part. -/
structure Rows {I : Type} [Fintype I] {U : I → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (B : Slot K F W) (j : ∀ i, U i →ₗ[K] W)
    (Q : ∀ i, Submodule K (U i)) (e : I → End K W) where
  V : I → Type
  [gV : ∀ i, AddCommGroup (V i)]
  [mV : ∀ i, Module K (V i)]
  [fV : ∀ i, FiniteDimensional K (V i)]
  D : ∀ i, Slot K F (V i)
  enter : ∀ i, V i →ₗ[K] W
  inj : ∀ i, Function.Injective (enter i)
  natural : ∀ i m x, B.op m (enter i x) = enter i ((D i).op m x)
  fixed : ∀ i x, e i (enter i x) = enter i x
  orth : ∀ i k, k ≠ i → ∀ x, e i (enter k x) = 0
  dimension : (∑ i, finrank K (V i)) = finrank K W
  inc : ∀ i, U i →ₗ[K] V i
  factor : ∀ i x, enter i (inc i x) = j i x
  vertical : ∀ i, Submodule K (V i)
  stable : ∀ i, (D i).Stable (vertical i)
  induced : ∀ i, (vertical i).comap (inc i) = Q i

attribute [instance] Rows.gV Rows.mV Rows.fV

/-- The two branches from a full summand of Ξ. -/
structure Parts (H N : Stage w E F) where
  path : H.Path N
  other : Packet w
  cut : Packet.Cut (H.packet balls full) (N.packet balls full) other
  residual : Swap w other
  follow : ∀ Z ∈ residual.targets, Comes balls full H Z

section One
variable {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    {r₀ : U → WithTop ℝ} {a₀ : V ⊗[K] U → WithTop ℝ}

private theorem range_tensor (f : U →ₗ[K] W) (hf : Function.Injective f) :
    LinearMap.range (TensorProduct.map (LinearMap.id : V →ₗ[K] V) f) =
    LinearMap.range (subR (LinearMap.range f) V) := by
  let d := LinearEquiv.ofInjective f hf
  let c := TensorProduct.congr (LinearEquiv.refl K V) d
  have he : TensorProduct.map LinearMap.id f =
      (subR (LinearMap.range f) V).comp c.toLinearMap := by
    ext v u
    rfl
  rw [he,LinearMap.range_comp_of_range_eq_top _ c.range]

theorem parts (P : Submodule K V) (Q : Submodule K W)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) (hP : A.Stable P) (hQ : B.Stable Q)
    (D : Slot K F U) (hr₀ : IsNorm w r₀) (ha₀ : IsNorm w a₀)
    (f : U →ₗ[K] W) (hf : Function.Injective f)
    (nat : ∀ m x, B.op m (f x) = f (D.op m x))
    (rEq : r ∘ f = r₀) (aEq : a ∘ TensorProduct.map LinearMap.id f = a₀) :
    Nonempty (Parts balls full (sides hs hr ha A B) (sides hs hr₀ ha₀ A D)) := by
  let H := sides hs hr ha A B
  let N := sides hs hr₀ ha₀ A D
  let T := LinearMap.range f
  have hT : B.Stable T := by
    rintro m _ ⟨x,rfl⟩
    exact ⟨D.op m x,(nat m x).symm⟩
  obtain ⟨r',hr',hqr⟩ := hr.quotient balls full _ T.mkQ_surjective
  obtain ⟨a',ha',hqa⟩ := ha.quotient balls full _ (surjectiveR (V := V) T balls full hr)
  let O := H.outRight T hT hr' ha'
  have hout := H.outR_path T hT hr' ha' hqr hqa
  have hQ' : O.B.Stable (Q.map T.mkQ) := by
    rintro m _ ⟨x,hx,rfl⟩
    exact ⟨B.op m x,hQ m x hx,rfl⟩
  obtain ⟨M,hM,_⟩ := swap_paths balls full P (Q.map T.mkQ) hs hr' ha' A O.B hP hQ'
  let c := cutR T balls full hs hr ha hr' ha' hqr hqa
  let k : Stage.Arrow N H := ⟨LinearMap.id,f,fun _ _ => rfl,nat⟩
  have pth : H.Path N := .pull (.here _) k (right_injective _ hf) rfl rEq aEq
  let cut : Packet.Cut (H.packet balls full) (N.packet balls full) (O.packet balls full) := {
    i := TensorProduct.map LinearMap.id f
    p := outR T V
    injective := right_injective _ hf
    exact := (range_tensor f hf).trans c.exact
    sub := aEq
    sub' := by
      change projective s r ∘ TensorProduct.map LinearMap.id f = projective s r₀
      rw [← rEq]
      exact funext (right_ref balls full hr f hf)
    quot := hqa
    quot' := c.quot'
  }
  refine ⟨⟨pth,_,cut,M,?_⟩⟩
  intro Z hZ
  obtain ⟨Y,hY,eY⟩ := hM Z hZ
  exact ⟨Y,hout.trans hY,eY⟩

end One


private theorem zero_rest (L : Multiset (Packet w)) (h : total Packet.rank L = 0) :
    ∀ Z ∈ L, Z.rank = 0 := by
  have nn (D : Multiset (Packet w)) : 0 ≤ total Packet.rank D := by
    induction D using Multiset.induction_on with
    | empty => exact le_rfl
    | cons z d ih =>
      change 0 ≤ ((z ::ₘ d).map Packet.rank).sum
      rw [Multiset.map_cons,Multiset.sum_cons]
      exact add_nonneg z.rank_nonneg ih
  intro Z hz
  obtain ⟨M,hm⟩ := Multiset.exists_cons_of_mem hz
  change (L.map Packet.rank).sum = 0 at h
  rw [hm,Multiset.map_cons,Multiset.sum_cons] at h
  exact le_antisymm ((le_add_of_nonneg_right (nn M)).trans_eq h) Z.rank_nonneg

section Many
variable {I : Type} [Fintype I] {U : I → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, FiniteDimensional K (U i)]

/-- Filter by the Xʲ summands first. On each successive quotient
restrict to Tʲ and pass to Xʲ/Tʲ. Both of these branches remain
available for every subsequent tensor position. -/
theorem Rows.paths (P : Submodule K V) (Q : ∀ i, Submodule K (U i))
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (A : Slot K E V) (B : Slot K F W) (hP : A.Stable P)
    (C : ∀ i, Slot K F (U i))
    (j : ∀ i, U i →ₗ[K] W) (inj : ∀ i, Function.Injective (j i))
    (nat : ∀ i m x, B.op m (j i x) = j i ((C i).op m x))
    (e : I → W →ₗ[K] W)
    (gain : ∀ i x, a x ≤ a (TensorProduct.map LinearMap.id (e i) x))
    (gain' : ∀ i x, r x ≤ r (e i x)) (D : Rows B j Q e) :
    let H := sides hs hr ha A B
    let M := fun i => sides hs (hr.pullback (D.enter i) (D.inj i))
      (ha.pullback _ (right_injective (D.enter i) (D.inj i))) A (D.D i)
    let N := fun i => sides hs (hr.pullback (j i) (inj i))
      (ha.pullback _ (right_injective (j i) (inj i))) A (C i)
    ∃ rest, Packet.Refines (H.packet balls full)
        (Finset.univ.val.map (fun i => (M i).packet balls full) + rest) ∧
      (∀ Z ∈ rest, Z.rank = 0) ∧ (∀ i, H.Path (M i)) ∧
      (∀ i, Nonempty (Parts balls full (M i) (N i))) ∧
      (∀ i, (C i).Stable (Q i)) := by
  intro H M N
  obtain ⟨path,rest,xi,_⟩ :=
    xi_paths balls full hs hr ha A B D.D D.enter D.inj D.natural e gain gain' D.fixed D.orth
  have inc_nat (i : I) (m : End K F) (x : U i) :
      (D.D i).op m (D.inc i x) = D.inc i ((C i).op m x) := by
    apply D.inj i
    rw [← D.natural,D.factor,D.factor,nat]
  refine ⟨rest,xi,?_,path,?_,?_⟩
  · apply zero_rest
    have mass := (xi.sum balls full).1
    simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_map] at mass
    change (∑ i, (finrank K (V ⊗[K] D.V i) : ℝ)) + total Packet.rank rest =
      (finrank K (V ⊗[K] W) : ℝ) at mass
    rw [← Nat.cast_sum] at mass
    simp only [finrank_tensorProduct,← Finset.mul_sum,D.dimension] at mass
    exact add_left_cancel (mass.trans (add_zero _).symm)
  · intro i
    have inj' : Function.Injective (D.inc i) := by
      intro x y he
      apply inj i
      rw [← D.factor,← D.factor,he]
    refine parts balls full P (D.vertical i) hs (hr.pullback (D.enter i) (D.inj i))
      (ha.pullback _ (right_injective (D.enter i) (D.inj i))) A (D.D i) hP (D.stable i)
      (C i) (hr.pullback (j i) (inj i)) (ha.pullback _ (right_injective (j i) (inj i)))
      (D.inc i) inj' (inc_nat i) ?_ ?_
    · exact funext fun x => congrArg r (D.factor i x)
    · have he : (D.enter i).comp (D.inc i) = j i := LinearMap.ext (D.factor i)
      funext x
      simp only [Function.comp_apply,TensorProduct.map_map,LinearMap.id_comp,he]
  · intro i m x hx
    rw [← D.induced,Submodule.mem_comap] at hx ⊢
    rw [← inc_nat]
    exact D.stable i m _ hx

end Many
end Xi
end LeanK6.Flag.TensorSlots
