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

public import LeanK6.TensorNorms.Filtrations.Path
public import LeanK6.TensorNorms.Filtrations.SplitProjection

@[expose] public section

/-!
# The simultaneous Ξ refinement (§6.2)

Integral operators on the ambient space separate T^j from the other summands. In §6.2
these are the projections onto X^j. After quotienting by one embedded subspace, the
remaining operators factor through the quotient and remain contractive for both norms.
The unused quotients form a single residual summand of possibly zero dimension.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal
open scoped TensorProduct

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
    {I : Type*} {A : I → Packet w} {root : Packet w}

namespace Xi

/-- A detector need only fix one chosen image and vanish on the other
images. It need not have image equal to that chosen image, and after
a quotient it can land back in the original ambient packet. -/
def Separated (F : Finset I) (root : Packet w) (A : I → Packet w)
    (j : ∀ i, (A i).V →ₗ[K] root.V) : Prop :=
  ∀ i ∈ F, (∀ x, (A i).act x ≤ root.act (j i x)) ∧
    (∀ x, (A i).ref x ≤ root.ref (j i x)) ∧
    ∃ (P : Packet w) (d : root.V →ₗ[K] P.V),
    (∀ x, root.act x ≤ P.act (d x)) ∧
    (∀ x, root.ref x ≤ P.ref (d x)) ∧
    (∀ x, P.act (d (j i x)) = (A i).act x) ∧
    (∀ x, P.ref (d (j i x)) = (A i).ref x) ∧
    (∀ k ∈ F, k ≠ i → ∀ x, d (j k x) = 0)

/-- The flag has the prescribed active cells and one remainder. The isometries of
`Packet.Cut` hold after every quotient. -/
theorem refine (balls : ScalarBalls w) (full : Function.Surjective w)
    {F : Finset I} {j : ∀ i, (A i).V →ₗ[K] root.V} (h : Separated F root A j) :
    ∃ B : Packet w, Packet.Refines root (F.val.map A + {B}) := by
  induction F using Finset.cons_induction generalizing root with
  | empty => exact ⟨root,by simpa using Packet.Refines.leaf root⟩
  | cons i s hi ih =>
    obtain ⟨ha,hr,P,d,da,dr,e₁,e₂,-⟩ := h i (Finset.mem_cons.mpr (.inl rfl))
    have eact : root.act ∘ j i = (A i).act := by
      funext x
      exact le_antisymm ((da _).trans_eq (e₁ x)) (ha x)
    have eref : root.ref ∘ j i = (A i).ref := by
      funext x
      exact le_antisymm ((dr _).trans_eq (e₂ x)) (hr x)
    have inj : Function.Injective (j i) := by
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro x hx
      rw [← (A i).law.top,← eact,Function.comp_apply,hx,root.law.zero]
    let M := LinearMap.range (j i)
    obtain ⟨a,na,qa⟩ := root.law.quotient balls full _ M.mkQ_surjective
    obtain ⟨r,nr,qr⟩ := root.base.quotient balls full _ M.mkQ_surjective
    let U : Packet w := ⟨(root.V ⧸ M), a,r,na,nr⟩
    let cut : Packet.Cut root (A i) U := {
      i := j i
      p := M.mkQ
      injective := inj
      exact := M.ker_mkQ.symm
      sub := eact
      sub' := eref
      quot := qa
      quot' := qr }
    let j' : ∀ k, (A k).V →ₗ[K] U.V := fun k => M.mkQ.comp (j k)
    have next : Separated s U A j' := by
      intro k hk
      have hki : i ≠ k := fun e => hi (e ▸ hk)
      obtain ⟨ka,kr,Q,g,ga,gr,t₁,t₂,kg⟩ := h k (Finset.mem_cons.mpr (.inr hk))
      have hkern : M ≤ LinearMap.ker g := by
        rintro _ ⟨x,rfl⟩
        exact LinearMap.mem_ker.mpr (kg i (Finset.mem_cons.mpr (.inl rfl)) hki x)
      let g' := M.liftQ g hkern
      have hg (x) : g' (M.mkQ x) = g x := LinearMap.congr_fun (M.liftQ_mkQ g hkern) x
      refine ⟨fun x => (ka x).trans (qa.le _),fun x => (kr x).trans (qr.le _),
         Q,g',?_,?_,?_,?_,?_⟩
      · intro y
        obtain ⟨x,hx,ex⟩ := (qa y).2
        change a y ≤ Q.act (g' y)
        rw [← ex,← hx,hg]
        exact ga x
      · intro y
        obtain ⟨x,hx,ex⟩ := (qr y).2
        change r y ≤ Q.ref (g' y)
        rw [← ex,← hx,hg]
        exact gr x
      · intro x
        change Q.act (g' (M.mkQ (j k x))) = _
        rw [hg,t₁]
      · intro x
        change Q.ref (g' (M.mkQ (j k x))) = _
        rw [hg,t₂]
      · intro l hl hne x
        change g' (M.mkQ (j l x)) = _
        rw [hg,kg l (Finset.mem_cons.mpr (.inr hl)) hne]
    obtain ⟨B,hB⟩ := ih next
    refine ⟨B,?_⟩
    rw [Finset.cons_val,Multiset.map_cons,Multiset.cons_add,← Multiset.singleton_add]
    exact .split cut (.leaf _) hB

/-- The usual form, in which the separating operators are the ambient
summand projections. Only their effect on the chosen subspaces enters
the construction. -/
theorem from_summands [Fintype I] (balls : ScalarBalls w) (full : Function.Surjective w)
    (j : ∀ i, (A i).V →ₗ[K] root.V) (e : I → root.V →ₗ[K] root.V)
    (act : ∀ i x, root.act (j i x) = (A i).act x)
    (ref : ∀ i x, root.ref (j i x) = (A i).ref x)
    (gain : ∀ i x, root.act x ≤ root.act (e i x))
    (gain' : ∀ i x, root.ref x ≤ root.ref (e i x))
    (fix : ∀ i x, e i (j i x) = j i x)
    (orth : ∀ i k, k ≠ i → ∀ x, e i (j k x) = 0) :
    ∃ B : Packet w, Packet.Refines root (Finset.univ.val.map A + {B}) := by
  apply refine balls full (j := j)
  intro i _
  exact ⟨fun x => (act i x).ge,fun x => (ref i x).ge,root,e i,gain i,gain' i,
    fun x => by rw [fix,act], fun x => by rw [fix,ref],fun k _ => orth i k⟩


section Tensor
open LeanK6.Flag.TensorCut
attribute [local implicit_reducible] space
variable {V W Z : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] {s : V → WithTop ℝ} {r : W → WithTop ℝ}
    {a : V ⊗[K] W → WithTop ℝ}

theorem right_injective (j : Z →ₗ[K] W) (hj : Function.Injective j) :
    Function.Injective (TensorProduct.map (LinearMap.id (M := V)) j) := by
  obtain ⟨d,hd⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  exact Function.LeftInverse.injective (g := TensorProduct.map LinearMap.id d)
    (tensor_inverse LinearMap.id j LinearMap.id d (fun _ => rfl)
      (fun x => LinearMap.congr_fun hd x))

variable [FiniteDimensional K W]

/-- The reference norm restriction is valid for arbitrary injective
maps, without requiring that a *categorical* projection back onto
the given subspace be integral. -/
theorem right_ref (balls : ScalarBalls w) (full : Function.Surjective w)
    (hr : IsNorm w r) (j : Z →ₗ[K] W) (hj : Function.Injective j)
    (x : V ⊗[K] Z) :
    projective s r (TensorProduct.map LinearMap.id j x) = projective s (r ∘ j) x := by
  obtain ⟨d,hd⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let M := LinearMap.range j
  obtain ⟨p,hp,hc⟩ := hr.projection balls full M
  let u := d.comp (M.subtype.comp p)
  have hu (x) : u (j x) = x := by
    have he : p (j x) = (⟨j x,LinearMap.mem_range_self j x⟩ : M) :=
      hp ⟨j x,LinearMap.mem_range_self j x⟩
    rw [show u (j x) = d (p (j x)) by rfl,he]
    exact LinearMap.congr_fun hd x
  have proj (y : M) : j (d y) = y := by
    obtain ⟨y,⟨x,rfl⟩⟩ := y
    exact congrArg j (LinearMap.congr_fun hd x)
  have gain (x) : r x ≤ r (j (u x)) := by
    change r x ≤ r (j (d (p x)))
    rw [proj]
    exact hc x
  exact projective_embedding LinearMap.id j LinearMap.id u (fun _ => rfl) hu
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) gain x

variable [Fintype I] [FiniteDimensional K V]

/-- Construct Ξ on a right tensor factor, given the embeddings and
the ambient summand projections. Only the two ordinary integrality
bounds for those projections are required. -/
theorem tensor (balls : ScalarBalls w) (full : Function.Surjective w)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, FiniteDimensional K (U i)]
    (j : ∀ i, U i →ₗ[K] W) (inj : ∀ i, Function.Injective (j i))
    (e : I → W →ₗ[K] W)
    (gain : ∀ i x, a x ≤ a (TensorProduct.map LinearMap.id (e i) x))
    (gain' : ∀ i x, r x ≤ r (e i x))
    (fix : ∀ i x, e i (j i x) = j i x)
    (orth : ∀ i k, k ≠ i → ∀ x, e i (j k x) = 0) :
    ∃ B : Packet w, Packet.Refines (space balls full hs hr ha)
      (Finset.univ.val.map (fun i => space balls full hs (hr.pullback (j i) (inj i))
        (ha.pullback _ (right_injective (j i) (inj i)))) + {B}) := by
  apply from_summands balls full (fun i => TensorProduct.map LinearMap.id (j i))
    (fun i => TensorProduct.map LinearMap.id (e i))
  · exact fun _ _ => rfl
  · exact fun i x => right_ref balls full hr (j i) (inj i) x
  · exact gain
  · exact fun i => projective_map LinearMap.id (e i) (fun _ => le_rfl) (gain' i)
  · intro i x
    have he : (e i).comp (j i) = j i := LinearMap.ext (fix i)
    change TensorProduct.map (LinearMap.id (M := V)) (e i)
      (TensorProduct.map LinearMap.id (j i) x) = TensorProduct.map LinearMap.id (j i) x
    rw [TensorProduct.map_map,LinearMap.id_comp,he]
  · intro i k h x
    have he : (e i).comp (j k) = 0 := LinearMap.ext (orth i k h)
    change TensorProduct.map (LinearMap.id (M := V)) (e i)
      (TensorProduct.map LinearMap.id (j k) x) = 0
    rw [TensorProduct.map_map,he]
    simp

end Tensor

end Xi
end LeanK6.Flag.TensorSlots

end

/-!
# Successive restrictions, quotients and a single projection (§6.2)

At each step an operator acts on the normed space. If the last operator is the
identity, the sequence of restrictions and quotients has a presentation by one
numerator in the original word and one quotient map invariant under the initial
operator. In the application, the original ambient norm measures the projected
representatives.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal Module
open scoped TensorProduct
variable {K : Type} [Field K]
    {V W U Y : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [AddCommGroup Y] [Module K Y]
    {s : V → WithTop ℝ} {t : W → WithTop ℝ} {r : U → WithTop ℝ}
    {f : V →ₗ[K] V} {g : W →ₗ[K] W} {h : U →ₗ[K] U}

/-- Arbitrary maps presenting a quotient can be composed without any
choice of a splitting preserving both norms. -/
theorem push_push {p : V →ₗ[K] W} {q : W →ₗ[K] U}
    (hp : IsQuotient p s t) (hq : IsQuotient q t r) :
    IsQuotient (q.comp p) s r := by
  intro y
  constructor
  · rintro x rfl
    exact (hp.le x).trans (hq.le (p x))
  · obtain ⟨u,hu,hu'⟩ := (hq y).2
    obtain ⟨x,hx,hx'⟩ := (hp u).2
    exact ⟨x,by rw [LinearMap.comp_apply,hx,hu],hx'.trans hu'⟩

structure Flat (s : V → WithTop ℝ) (f : V →ₗ[K] V)
    (t : W → WithTop ℝ) (g : W →ₗ[K] W) where
  numerator : Submodule K V
  π : numerator →ₗ[K] W
  quotient : IsQuotient π (fun x : numerator => s x) t
  stable : ∀ x : numerator, f x ∈ numerator
  square : ∀ x : numerator, π ⟨f x,stable x⟩ = g (π x)

namespace Flat
variable (D : Flat s f t g)

def start (s : V → WithTop ℝ) (f : V →ₗ[K] V) : Flat s f s f where
  numerator := ⊤
  π := (⊤ : Submodule K V).subtype
  quotient := by
    intro y
    refine ⟨?_,⟨⟨y,Submodule.mem_top⟩,rfl,rfl⟩⟩
    rintro x rfl
    exact le_rfl
  stable _ := Submodule.mem_top
  square _ := rfl

def push (q : W →ₗ[K] U) (hq : IsQuotient q t r)
    (comm : ∀ x, q (g x) = h (q x)) : Flat s f r h where
  numerator := D.numerator
  π := q.comp D.π
  quotient := push_push D.quotient hq
  stable := D.stable
  square x := by rw [LinearMap.comp_apply,D.square,comm,LinearMap.comp_apply]

include D in
/-- After a restriction the numerator is the inverse image of the chosen subspace under
the preceding quotient. -/
theorem pull (j : U →ₗ[K] W) (inj : Function.Injective j)
    (comm : ∀ x, g (j x) = j (h x)) :
    Nonempty (Flat s f (t ∘ j) h) := by
  obtain ⟨d,hd⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have hj (x) : d (j x) = x := LinearMap.congr_fun hd x
  let N := D.numerator
  let P := ((LinearMap.range j).comap D.π).map N.subtype
  have sub : P ≤ D.numerator := Submodule.map_subtype_le _ _
  let ι := Submodule.inclusion sub
  let π := d.comp (D.π.comp ι)
  have lift (x : P) : j (π x) = D.π (ι x) := by
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp x.property
    obtain ⟨z,hz⟩ := (show D.π y ∈ LinearMap.range j from hy)
    have hyx : y = ι x := Subtype.ext he
    change j (d (D.π (ι x))) = D.π (ι x)
    rw [← hyx,← hz,hj]
  have stable (x : P) : f x ∈ P := by
    refine Submodule.mem_map.mpr ⟨⟨f x,D.stable (ι x)⟩,?_,rfl⟩
    change D.π ⟨f (ι x),D.stable (ι x)⟩ ∈ LinearMap.range j
    rw [D.square,← lift,comm]
    exact LinearMap.mem_range_self _ _
  refine ⟨⟨P,π,?_,stable,?_⟩⟩
  · intro z
    constructor
    · rintro x rfl
      rw [Function.comp_apply,lift]
      exact D.quotient.le (ι x)
    · obtain ⟨y,hy,he⟩ := (D.quotient (j z)).2
      have hmem : y.val ∈ P :=
        Submodule.mem_map.mpr ⟨y,show D.π y ∈ LinearMap.range j from ⟨z,hy.symm⟩,rfl⟩
      refine ⟨⟨y.val,hmem⟩,inj ?_,he⟩
      rw [lift]
      exact hy
  · intro x
    apply inj
    rw [lift,← comm,lift]
    exact D.square (ι x)

end Flat

/-- Induced endomorphisms along successive refinements of the exterior factors. -/
inductive History (s : V → WithTop ℝ) (f : V →ₗ[K] V) :
    {W : Type} → [AddCommGroup W] → [Module K W] →
    (W → WithTop ℝ) → (W →ₗ[K] W) → Prop
  | start : History s f s f
  | pull {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
      {t : W → WithTop ℝ} {g : W →ₗ[K] W} {h : U →ₗ[K] U}
      (prev : History s f t g) (j : U →ₗ[K] W) (inj : Function.Injective j)
      (comm : ∀ x, g (j x) = j (h x)) : History s f (t ∘ j) h
  | push {W U : Type} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
      {t : W → WithTop ℝ} {r : U → WithTop ℝ} {g : W →ₗ[K] W} {h : U →ₗ[K] U}
      (prev : History s f t g) (q : W →ₗ[K] U) (hq : IsQuotient q t r)
      (comm : ∀ x, q (g x) = h (q x)) : History s f r h

theorem History.flatten (D : History s f t g) : Nonempty (Flat s f t g) := by
  induction D with
  | start => exact ⟨Flat.start _ _⟩
  | pull _ j inj comm ih =>
    obtain ⟨M⟩ := ih
    exact M.pull j inj comm
  | push _ q hq comm ih =>
    obtain ⟨M⟩ := ih
    exact ⟨M.push q hq comm⟩

variable {w : AddValuation K (WithTop ℝ)} {c : ℝ} [FiniteDimensional K V]

/-- Final representatives in the original numerator with a prescribed
middle restriction. Their map to the final quotient is still onto. -/
theorem Flat.project (D : Flat s f t (LinearMap.id (R := K)))
    (hs : IsNorm w s) (balls : ScalarBalls w) (full : Function.Surjective w)
    (actual : Submodule K V) (lands : ∀ x, f x ∈ actual)
    (cost : Gain (-c) s s f) :
    ∃ u : W → WithTop ℝ, IsNorm w u ∧ Projectable w c t u ∧
      IsQuotient (D.π.comp (Submodule.inclusion (inf_le_left (b := actual))))
        (fun z : ↥(D.numerator ⊓ actual) => s z) u := by
  let Q := D.numerator ⊓ actual
  let j := D.π.comp (Submodule.inclusion (show Q ≤ D.numerator from inf_le_left))
  have keep (x : D.numerator) : f x ∈ Q := ⟨D.stable x, lands x⟩
  have fix (x : D.numerator) : j ⟨f x,keep x⟩ = D.π x := D.square x
  have onto : Function.Surjective j := by
    intro y
    obtain ⟨x,rfl⟩ := D.quotient.surjective y
    exact ⟨_,fix x⟩
  obtain ⟨u,hu,hq⟩ := (hs.restrict Q).quotient balls full j onto
  exact ⟨u,hu,.bySquare hs D.numerator Q D.π j D.quotient hq f cost keep fix,hq⟩


section Middle
variable {Z : Type} [AddCommGroup Z] [Module K Z]

/-- Maps on the untouched middle factor commute with the successive pullbacks and
pushforwards on the exterior factors. -/
inductive Exterior (K W : Type) [Field K] [AddCommGroup W] [Module K W]
    {V : Type} [AddCommGroup V] [Module K V] (α : V ⊗[K] W → WithTop ℝ) :
    {Z : Type} → [AddCommGroup Z] → [Module K Z] →
    (Z ⊗[K] W → WithTop ℝ) → Prop
  | start : Exterior K W α α
  | pull {U Z : Type} [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
      {t : U ⊗[K] W → WithTop ℝ} (prev : Exterior K W α t)
      (j : Z →ₗ[K] U) (inj : Function.Injective j) :
      Exterior K W α (t ∘ TensorProduct.map j LinearMap.id)
  | push {U Z : Type} [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
      {t : U ⊗[K] W → WithTop ℝ} {r : Z ⊗[K] W → WithTop ℝ}
      (prev : Exterior K W α t) (p : U →ₗ[K] Z)
      (hq : IsQuotient (TensorProduct.map p LinearMap.id) t r) :
      Exterior K W α r

variable {α : V ⊗[K] W → WithTop ℝ} {β : Z ⊗[K] W → WithTop ℝ}

omit [FiniteDimensional K V] in
theorem Exterior.history (D : Exterior K W α β) (m : W →ₗ[K] W) :
    History α (TensorProduct.map LinearMap.id m) β (TensorProduct.map LinearMap.id m) := by
  induction D with
  | start => exact .start
  | pull _ j inj ih =>
    obtain ⟨d,hd⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    refine .pull ih (TensorProduct.map j LinearMap.id) ?_ ?_
    · exact Function.LeftInverse.injective (g := TensorProduct.map d LinearMap.id)
        (tensor_inverse j LinearMap.id d LinearMap.id
          (fun x => LinearMap.congr_fun hd x) (fun _ => rfl))
    · intro x
      simp only [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
  | push _ p hq ih =>
    refine .push ih _ hq ?_
    intro x
    simp only [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]

open LeanK6.Flag.TensorCut

omit [FiniteDimensional K V] in
theorem middle_lands (S : Submodule K W) (m : W →ₗ[K] W)
    (lands : ∀ x, m x ∈ S) (v : V ⊗[K] W) :
    TensorProduct.map LinearMap.id m v ∈ LinearMap.range (subR S V) := by
  refine ⟨TensorProduct.map LinearMap.id (m.codRestrict S lands) v,?_⟩
  rw [subR,TensorProduct.map_map,LinearMap.id_comp]
  rfl

omit [FiniteDimensional K V] in
theorem middle_fixed (S : Submodule K W) (m : W →ₗ[K] W)
    (fix : ∀ x ∈ S, m x = x) (v : Z ⊗[K] S) :
    TensorProduct.map LinearMap.id m (subR S Z v) = subR S Z v := by
  have he : m.comp S.subtype = S.subtype :=
    LinearMap.ext (fun x => fix _ x.property)
  rw [subR,TensorProduct.map_map,LinearMap.id_comp,he]

/-- The final numerator is the intersection with the prescribed middle subobject. -/
structure TopProjection (w : AddValuation K (WithTop ℝ)) (c : ℝ)
    (α : V ⊗[K] W → WithTop ℝ) (S : Submodule K W) (old new : Y → WithTop ℝ) where
  pre : Submodule K (V ⊗[K] W)
  π : pre →ₗ[K] Y
  fromAll : IsQuotient π (fun z : pre => α z) old
  fromActual : IsQuotient (π.comp (Submodule.inclusion
    (show pre ⊓ LinearMap.range (subR S V) ≤ pre from inf_le_left)))
      (fun z : ↥(pre ⊓ LinearMap.range (subR S V)) => α z) new
  projection : Projectable w c old new

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, FiniteDimensional K (S i)] [∀ i, Nontrivial (S i)] [FiniteDimensional K W]
    (A : SplitAct K S W) (T : Submodule K W) {a₀ : A.hom A → WithTop ℝ}
    {old : Y → WithTop ℝ}

attribute [local instance] tpFinite

/-- From the split simple-channel trace estimates, build an admissible
projection on the middle factor. Descend its bound through any number
of exterior restrictions and quotients. No factor depending on that
number or on the tensor length of the middle object is incurred. -/
theorem single_projection (balls : ScalarBalls w) (full : Function.Surjective w)
    (ha : IsNorm w a₀) (hα : IsNorm w α) (hw : IsNorm w t)
    (hT : A.Stable T) (tests : ∀ j, A.Test j w (c : WithTop ℝ) a₀)
    (action : ∀ (e : A.hom A) x, a₀ e + α x ≤ α (TensorProduct.map LinearMap.id e.val x))
    (exterior : Exterior K W α β) (F : Z ⊗[K] T →ₗ[K] Y)
    (ho : IsQuotient F (β ∘ subR T Z) old) :
    ∃ new : Y → WithTop ℝ, IsNorm w new ∧ Nonempty (TopProjection w c α T old new) := by
  obtain ⟨e,he,hE⟩ := A.projection T hT tests ha balls full
  let m := TensorProduct.map (LinearMap.id (M := V) (R := K)) e.val
  have cost : Gain (-c) α α m := by
    have h := add_le_add_right he ((-c : ℝ) : WithTop ℝ)
    rw [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h
    exact gain_of_composition _ h (action e)
  have H : History α m (β ∘ subR T Z) LinearMap.id :=
    .pull (exterior.history e.val) _ (injectiveR T balls full hw)
      (middle_fixed T e.val hE.fixes)
  have J : History α m old LinearMap.id := .push H F ho (fun _ => rfl)
  obtain ⟨D⟩ := J.flatten
  obtain ⟨new,hn,hp,hq⟩ := D.project hα balls full
    (LinearMap.range (subR T V)) (middle_lands T e.val hE.lands) cost
  exact ⟨new,hn,⟨⟨D.numerator,D.π,D.quotient,hq,hp⟩⟩⟩

end Middle

end LeanK6.Flag.TensorSlots

end
