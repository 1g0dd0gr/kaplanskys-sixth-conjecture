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

public import LeanK6.TensorNorms.Filtrations.Square

@[expose] public section

/-!
# The two orders of a tensor cut

Start with two subspaces, one in each tensor factor, an arbitrary norm on the full
product and a one-cut projective norm. The two orders of restriction and quotient
induce the same reference norm on the changed cell.
-/

noncomputable section
namespace LeanK6.Flag
open LeanK6.Orthogonal Module
open scoped TensorProduct

namespace TensorCut

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [FiniteDimensional K V] [FiniteDimensional K W]
variable {s : V → WithTop ℝ} {r : W → WithTop ℝ}
variable (P : Submodule K V) (Q : Submodule K W)

abbrev subL (W : Type) [AddCommGroup W] [Module K W] :
    (P ⊗[K] W) →ₗ[K] (V ⊗[K] W) :=
  TensorProduct.map P.subtype LinearMap.id

abbrev outL (W : Type) [AddCommGroup W] [Module K W] :
    (V ⊗[K] W) →ₗ[K] ((V ⧸ P) ⊗[K] W) :=
  TensorProduct.map P.mkQ LinearMap.id

abbrev subR (V : Type) [AddCommGroup V] [Module K V] :
    (V ⊗[K] Q) →ₗ[K] (V ⊗[K] W) :=
  TensorProduct.map LinearMap.id Q.subtype

abbrev outR (V : Type) [AddCommGroup V] [Module K V] :
    (V ⊗[K] W) →ₗ[K] (V ⊗[K] (W ⧸ Q)) :=
  TensorProduct.map LinearMap.id Q.mkQ

omit [FiniteDimensional K V] in
theorem retract (g : (V ⧸ P) →ₗ[K] V) (hg : ∀ y, P.mkQ (g y) = y) :
    ∃ f : V →ₗ[K] P, ∀ x, (f x : V) + g (P.mkQ x) = x := by
  let f : V →ₗ[K] P := (LinearMap.id - g.comp P.mkQ).codRestrict P (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (x - g (P.mkQ x)) = 0
    rw [map_sub,hg,sub_self])
  exact ⟨f,fun x => sub_add_cancel _ _⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem exactL (g : (V ⧸ P) →ₗ[K] V) (hg : ∀ y, P.mkQ (g y) = y) :
    LinearMap.range (subL P W) = LinearMap.ker (outL P W) := by
  obtain ⟨f,hf⟩ := retract P g hg
  have h₁ (z : P ⊗[K] W) : outL P W (subL P W z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have hz : P.mkQ (P.subtype x) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr x.property
      rw [subL,outL,TensorProduct.map_tmul,TensorProduct.map_tmul,hz,TensorProduct.zero_tmul]
    | add _ _ h k => rw [map_add,map_add,h,k,zero_add]
  have h₂ (z : V ⊗[K] W) :
      subL P W (TensorProduct.map f LinearMap.id z) +
      TensorProduct.map g LinearMap.id (outL P W z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [subL,outL,TensorProduct.map_tmul,LinearMap.id_apply,Submodule.subtype_apply]
      rw [← TensorProduct.add_tmul,hf]
    | add _ _ h k =>
      rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,k]
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact h₁ x
  · intro hz
    have h := h₂ z
    rw [hz,map_zero,add_zero] at h
    exact ⟨_,h⟩

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem exactR (g : (W ⧸ Q) →ₗ[K] W) (hg : ∀ y, Q.mkQ (g y) = y) :
    LinearMap.range (subR Q V) = LinearMap.ker (outR Q V) := by
  obtain ⟨f,hf⟩ := retract Q g hg
  have h₁ (z : V ⊗[K] Q) : outR Q V (subR Q V z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have hz : Q.mkQ (Q.subtype y) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr y.property
      rw [subR,outR,TensorProduct.map_tmul,TensorProduct.map_tmul,hz,TensorProduct.tmul_zero]
    | add _ _ h k => rw [map_add,map_add,h,k,zero_add]
  have h₂ (z : V ⊗[K] W) :
      subR Q V (TensorProduct.map LinearMap.id f z) +
      TensorProduct.map LinearMap.id g (outR Q V z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [subR,outR,TensorProduct.map_tmul,LinearMap.id_apply,Submodule.subtype_apply]
      rw [← TensorProduct.tmul_add,hf]
    | add _ _ h k =>
      rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,k]
  ext z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact h₁ x
  · intro hz
    have h := h₂ z
    rw [hz,map_zero,add_zero] at h
    exact ⟨_,h⟩

variable (balls : ScalarBalls w) (full : Function.Surjective w)
include balls full

omit [FiniteDimensional K W] in
theorem injectiveL (hs : IsNorm w s) : Function.Injective (subL P W) := by
  obtain ⟨f,hf,-⟩ := hs.projection balls full P
  exact Function.LeftInverse.injective (g := TensorProduct.map f LinearMap.id)
    (tensor_inverse P.subtype LinearMap.id f LinearMap.id hf (fun _ => rfl))

omit [FiniteDimensional K V] in
theorem injectiveR (hr : IsNorm w r) : Function.Injective (subR Q V) := by
  obtain ⟨f,hf,-⟩ := hr.projection balls full Q
  exact Function.LeftInverse.injective (g := TensorProduct.map LinearMap.id f)
    (tensor_inverse LinearMap.id Q.subtype LinearMap.id f (fun _ => rfl) hf)

omit [FiniteDimensional K V] in
theorem surjectiveR (hr : IsNorm w r) : Function.Surjective (outR Q V) := by
  obtain ⟨r',-,hq⟩ := hr.quotient balls full _ Q.mkQ_surjective
  exact (hq.tensor_right hr balls full (fun _ : V => 0)).surjective

omit [FiniteDimensional K W] in
theorem surjectiveL (hs : IsNorm w s) : Function.Surjective (outL P W) := by
  obtain ⟨s',-,hq⟩ := hs.quotient balls full _ P.mkQ_surjective
  exact (hq.tensor_left hs balls full (fun _ : W => 0)).surjective

theorem square (hs : IsNorm w s) (hr : IsNorm w r) :
    Square (subL P W) (subR Q V) (outR Q V) (subL P (W ⧸ Q)) (outR Q P) := by
  obtain ⟨r',-,hq⟩ := hr.quotient balls full _ Q.mkQ_surjective
  obtain ⟨g,hg,-⟩ := hr.splitting balls full _ hq
  refine ⟨injectiveL P balls full hs,injectiveR Q balls full hr,
    injectiveL P balls full hs,exactR Q g hg,?_⟩
  intro x
  simp only [subL,outR,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]

variable {a : V ⊗[K] W → WithTop ℝ}

local instance tensor_finite : FiniteDimensional K (V ⊗[K] W) :=
  Module.Finite.of_basis ((finBasis K V).tensorProduct (finBasis K W))

def space (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a) : Packet w where
  V := V ⊗[K] W
  act := a
  ref := projective (K := K) s r
  law := ha
  base := hs.projective_norm hr balls full

theorem restrictL (hs : IsNorm w s) (ha : IsNorm w a) : IsNorm w (a ∘ subL P W) :=
    ha.pullback (subL P W) (injectiveL P balls full hs)

theorem restrictR (hr : IsNorm w r) (ha : IsNorm w a) : IsNorm w (a ∘ subR Q V) :=
    ha.pullback (subR Q V) (injectiveR Q balls full hr)

def cutL {s' : (V ⧸ P) → WithTop ℝ} {a' : ((V ⧸ P) ⊗[K] W) → WithTop ℝ}
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (hs' : IsNorm w s') (ha' : IsNorm w a')
    (hq : IsQuotient P.mkQ s s') (h : IsQuotient (outL P W) a a') :
    Packet.Cut (space balls full hs hr ha)
      (space balls full (hs.restrict P) hr (restrictL P balls full hs ha))
      (space balls full hs' hr ha') where
  i := subL P W
  p := outL P W
  injective := injectiveL P balls full hs
  exact := by
    obtain ⟨g,hg,-⟩ := hs.splitting balls full _ hq
    exact exactL P g hg
  sub := rfl
  sub' := funext (hs.restrict_left balls full P r)
  quot := h
  quot' := hq.tensor_left hs balls full r

def cutR {r' : (W ⧸ Q) → WithTop ℝ} {a' : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (hr' : IsNorm w r') (ha' : IsNorm w a')
    (hq : IsQuotient Q.mkQ r r') (h : IsQuotient (outR Q V) a a') :
    Packet.Cut (space balls full hs hr ha)
      (space balls full hs (hr.restrict Q) (restrictR Q balls full hr ha))
      (space balls full hs hr' ha') where
  i := subR Q V
  p := outR Q V
  injective := injectiveR Q balls full hr
  exact := by
    obtain ⟨g,hg,-⟩ := hr.splitting balls full _ hq
    exact exactR Q g hg
  sub := rfl
  sub' := funext (hr.restrict_right balls full s Q)
  quot := h
  quot' := hq.tensor_right hr balls full s

/-- On the changed cell Z the reference norm is independent of the order, although the
induced ambient norms may differ. -/
def aligned (hs : IsNorm w s) (hr : IsNorm w r)
    {a b : (V ⊗[K] W) → WithTop ℝ} (ha : IsNorm w a) (hb : IsNorm w b) :
    Packet.Aligned (space balls full hs hr ha) (space balls full hs hr hb) where
  e := LinearEquiv.refl K _
  same _ := rfl

omit balls full [FiniteDimensional K V] [FiniteDimensional K W] in
theorem interchange (x : V ⊗[K] W) :
    outL P (W ⧸ Q) (outR Q V x) = outR Q (V ⧸ P) (outL P W x) := by
  simp only [outL,outR,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]

omit balls full [FiniteDimensional K V] [FiniteDimensional K W] in
theorem interchange_quotient {x : ((V ⧸ P) ⊗[K] W) → WithTop ℝ}
    {d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ} {y : ((V ⧸ P) ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hx : IsQuotient (outL P W) a x) (hd : IsQuotient (outR Q V) a d)
    (hy : IsQuotient (outL P (W ⧸ Q)) d y) :
    IsQuotient (outR Q (V ⧸ P)) x y := by
  intro z
  constructor
  · rintro u rfl
    obtain ⟨v,rfl,hv⟩ := (hx u).2
    rw [← hv,← interchange]
    exact (hd.le v).trans (hy.le _)
  · obtain ⟨u,hu,hu'⟩ := (hy z).2
    obtain ⟨v,hv,hv'⟩ := (hd u).2
    have e : outR Q (V ⧸ P) (outL P W v) = z := by rw [← interchange,hv,hu]
    refine ⟨outL P W v,e,le_antisymm ?_ ((hv'.trans hu').symm.le.trans (hx.le v))⟩
    obtain ⟨v',hv₁,hv₂⟩ := (hx (outL P W v)).2
    rw [← hv₂]
    exact (hd.le v').trans ((hy.le _).trans_eq (by rw [interchange,hv₁,e]))

private theorem space_congr {a' : (V ⊗[K] W) → WithTop ℝ}
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a) (ha' : IsNorm w a')
    (e : ∀ v, a v = a' v) : space balls full hs hr ha = space balls full hs hr ha' := by
  obtain rfl := funext e
  rfl

/-- The four cells in the two orders of the filtrations. The two
restrictions agree, and so do the two quotients. By additivity the
change on the other mixed cell is the negative of the change on
the distinguished one. -/
theorem grid (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    {r' : (W ⧸ Q) → WithTop ℝ} (hr' : IsNorm w r') (hq : IsQuotient Q.mkQ r r')
    {b : (P ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hb : IsNorm w b) (hbq : IsQuotient (outR Q P) (a ∘ subL P W) b)
    {d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hd : IsNorm w d) (hdq : IsQuotient (outR Q V) a d)
    {s' : (V ⧸ P) → WithTop ℝ} (hs' : IsNorm w s') (hp : IsQuotient P.mkQ s s')
    {x : ((V ⧸ P) ⊗[K] W) → WithTop ℝ}
    (hx : IsNorm w x) (hxq : IsQuotient (outL P W) a x)
    {y : ((V ⧸ P) ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hy : IsNorm w y) (hyq : IsQuotient (outL P (W ⧸ Q)) d y) :
    let root := space balls full hs hr ha
    let both := space balls full (hs.restrict P) (hr.restrict Q)
      (restrictR Q balls full hr (restrictL P balls full hs ha))
    let outside := space balls full hs' hr' hy
    let oldP := space balls full (hs.restrict P) hr' hb
    let newP := space balls full (hs.restrict P) hr' (restrictL P balls full hs hd)
    let oldQ := space balls full hs' (hr.restrict Q) (restrictR Q balls full hr hx)
    ∃ newQ : Packet w,
      Packet.Refines root (({both} + {oldP}) + ({oldQ} + {outside})) ∧
      Packet.Refines root (({both} + {newQ}) + ({newP} + {outside})) ∧
      newQ.mass - oldQ.mass = -(newP.mass - oldP.mass) := by
  intro root both outside oldP newP oldQ
  have hright := restrictR Q balls full hr ha
  obtain ⟨z,hz,hzq⟩ := hright.quotient balls full _
    (surjectiveL (W := Q) P balls full hs)
  let newQ := space balls full hs' (hr.restrict Q) hz
  have first : Packet.Refines root (({both} + {oldP}) + ({oldQ} + {outside})) :=
    .split (cutL P balls full hs hr ha hs' hx hp hxq)
      (.split (cutR Q balls full (hs.restrict P) hr (restrictL P balls full hs ha)
        hr' hb hq hbq) (.leaf _) (.leaf _))
      (.split (cutR Q balls full hs' hr hx hr' hy hq (interchange_quotient P Q hxq hdq hyq))
        (.leaf _) (.leaf _))
  have both_eq : both = space balls full (hs.restrict P) (hr.restrict Q)
      (restrictL P balls full hs hright) := by
    apply space_congr
    intro v
    simp only [Function.comp_apply, subL, subR, TensorProduct.map_map, LinearMap.comp_id,
      LinearMap.id_comp]
  have second : Packet.Refines root (({both} + {newQ}) + ({newP} + {outside})) := by
    rw [both_eq]
    exact .split (cutR Q balls full hs hr ha hr' hd hq hdq)
      (.split (cutL P balls full hs (hr.restrict Q) hright hs' hz hp hzq) (.leaf _) (.leaf _))
      (.split (cutL P balls full hs hr' hd hs' hy hp hyq) (.leaf _) (.leaf _))
  refine ⟨newQ,first,second,?_⟩
  have he := (first.sum balls full).2.trans (second.sum balls full).2.symm
  simp only [Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton] at he
  linarith only [he]

/-- For the insertion and opposite quotient π on the ambient tensor product, the change on
the distinguished cell measures the gain on the pullback. -/
theorem cell (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    {r' : (W ⧸ Q) → WithTop ℝ} (hr' : IsNorm w r')
    {b : (P ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hb : IsNorm w b) (hbq : IsQuotient (outR Q P) (a ∘ subL P W) b)
    {d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hd : IsNorm w d) (hdq : IsQuotient (outR Q V) a d)
    {Y D R : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup Y] [Module K Y] [AddCommGroup R] [Module K R]
    (h : D →ₗ[K] V ⊗[K] W) (z : D →ₗ[K] P ⊗[K] (W ⧸ Q))
    (hz : ∀ x, outR Q V (h x) = subL P (W ⧸ Q) (z x))
    (π : V ⊗[K] W →ₗ[K] R) (hi : Function.Injective (π.comp h))
    (hπ : ∀ x, π (subL P W x) = 0)
    {e : D → WithTop ℝ} (he₀ : IsNorm w e) (hin : Gain 0 e a h)
    (F : D →ₗ[K] Y) {old new : Y → WithTop ℝ}
    (ho : IsQuotient F e old)
    (hn : IsQuotient (F.comp (contract π h (subR Q V)))
      (a ∘ insertImage π h (subR Q V)) new) :
    IsCell w old new
      ((space balls full (hs.restrict P) hr' (restrictL P balls full hs hd)).mass -
        (space balls full (hs.restrict P) hr' hb).mass) := by
  have he := (square P Q balls full hs hr).cell balls full ha hd hdq hbq h z hz
    π hi hπ he₀ hin F ho hn
  simp only [Packet.mass,space,sub_sub_sub_cancel_right]
  exact he

/-- The norms of both quotient paths are always attained. -/
theorem quotient_paths (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a) :
    ∃ (r' : (W ⧸ Q) → WithTop ℝ)
      (b : (P ⊗[K] (W ⧸ Q)) → WithTop ℝ) (d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ),
      IsNorm w r' ∧ IsQuotient Q.mkQ r r' ∧ IsNorm w b ∧
      IsQuotient (outR Q P) (a ∘ subL P W) b ∧
      IsNorm w d ∧ IsQuotient (outR Q V) a d := by
  obtain ⟨r',hr',hQ⟩ := hr.quotient balls full _ Q.mkQ_surjective
  obtain ⟨b,hb,hbq⟩ := (restrictL P balls full hs ha).quotient balls full _
    (surjectiveR (V := P) Q balls full hr)
  obtain ⟨d,hd,hdq⟩ := ha.quotient balls full _ (surjectiveR (V := V) Q balls full hr)
  exact ⟨r',b,d,hr',hQ,hb,hbq,hd,hdq⟩

omit [FiniteDimensional K W] in
theorem lift_zero {D : Type} [AddCommGroup D] [Module K D]
    (hs : IsNorm w s) (h : D →ₗ[K] V ⊗[K] W)
    (hz : ∀ x, outR Q (V ⧸ P) (outL P W (h x)) = 0) :
    ∃ z : D →ₗ[K] P ⊗[K] (W ⧸ Q),
      ∀ x, outR Q V (h x) = subL P (W ⧸ Q) (z x) := by
  obtain ⟨s',-,hp⟩ := hs.quotient balls full _ P.mkQ_surjective
  obtain ⟨g,hg,-⟩ := hs.splitting balls full _ hp
  let f := subL P (W ⧸ Q)
  let u := ((outR Q V).comp h).codRestrict (LinearMap.range f) (by
    intro x
    rw [show LinearMap.range f = LinearMap.ker (outL P (W ⧸ Q)) from exactL P g hg,
      LinearMap.mem_ker,LinearMap.comp_apply,interchange,hz])
  let e := LinearEquiv.ofInjective f (injectiveL P balls full hs)
  refine ⟨e.symm.toLinearMap.comp u,?_⟩
  intro x
  exact (congrArg Subtype.val (e.apply_symm_apply (u x))).symm

omit [FiniteDimensional K W] in
theorem sub_zero (hs : IsNorm w s) (x : P ⊗[K] W) :
    outL P W (subL P W x) = 0 := by
  obtain ⟨s',-,hp⟩ := hs.quotient balls full _ P.mkQ_surjective
  obtain ⟨g,hg,-⟩ := hs.splitting balls full _ hp
  exact LinearMap.mem_ker.mp ((exactL (W := W) P g hg) ▸ LinearMap.mem_range_self (subL P W) x)

/-- Only the vanishing doubly-quotiented insertion and injectivity
of its first quotient are needed from the coevaluation geometry. -/
theorem cell_zero (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    {r' : (W ⧸ Q) → WithTop ℝ} (hr' : IsNorm w r')
    {b : (P ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hb : IsNorm w b) (hbq : IsQuotient (outR Q P) (a ∘ subL P W) b)
    {d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ}
    (hd : IsNorm w d) (hdq : IsQuotient (outR Q V) a d)
    {Y D : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup Y] [Module K Y]
    (h : D →ₗ[K] V ⊗[K] W)
    (hz : ∀ x, outR Q (V ⧸ P) (outL P W (h x)) = 0)
    (hi : Function.Injective ((outL P W).comp h))
    {e : D → WithTop ℝ} (he₀ : IsNorm w e) (hin : Gain 0 e a h)
    (F : D →ₗ[K] Y) {old new : Y → WithTop ℝ}
    (ho : IsQuotient F e old)
    (hn : IsQuotient (F.comp (contract (outL P W) h (subR Q V)))
      (a ∘ insertImage (outL P W) h (subR Q V)) new) :
    IsCell w old new
      ((space balls full (hs.restrict P) hr' (restrictL P balls full hs hd)).mass -
        (space balls full (hs.restrict P) hr' hb).mass) := by
  obtain ⟨z,hz'⟩ := lift_zero P Q balls full hs h hz
  exact cell P Q balls full hs hr ha hr' hb hbq hd hdq h z hz' (outL P W) hi
    (sub_zero P balls full hs) he₀ hin F ho hn

end TensorCut
end LeanK6.Flag
