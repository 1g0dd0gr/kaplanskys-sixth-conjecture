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

public import LeanK6.TensorNorms.Filtrations.Reach

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Stage
variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {w : AddValuation K (WithTop ℝ)}
    [FiniteDimensional K E] [FiniteDimensional K F] (S : Stage w E F)

theorem blind (f : End K F) (z : S.Out ⊗[K] (E ⊗[K] F)) :
    S.fold (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id f) z) =
      TensorProduct.map LinearMap.id (S.B.op f) (S.fold z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,h,k]
  | tmul l x =>
    obtain ⟨l,rfl⟩ := S.split.symm.surjective l
    induction l using TensorProduct.inductionOn with
    | add _ _ a b => simp only [map_add,TensorProduct.add_tmul,a,b]
    | tmul a b =>
      induction x using TensorProduct.inductionOn with
      | add _ _ c d => simp only [map_add,TensorProduct.tmul_add,c,d]
      | tmul c d =>
        rw [TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.id_apply,
          S.fold_apply,S.fold_apply,TensorProduct.map_tmul,LinearMap.id_apply,b.property]

theorem blind_gain (f : End K F) (h : LeanK6.Flag.Gain 0 S.a S.a
    (TensorProduct.map LinearMap.id (S.B.op f))) (z : S.Out ⊗[K] (E ⊗[K] F)) :
    S.delta z ≤ S.delta (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id f) z) := by
  rw [delta,Function.comp_apply,Function.comp_apply,S.blind]
  simpa only [WithTop.coe_zero,zero_add] using h (S.fold z)
end Stage
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [Nonempty B] {q : Matrix B P K} {g : Matrix P B K} {hg : q * g = 1}
    {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    {n : ℕ} {ρ : ℝ}
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
variable {T : Stage w E F}

theorem veneer (h : G.Spans) (k : G.letter.Integral S) (A : Present K
    (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta) (i : Fin n) :
    IsQuotient (TensorProduct.map A.q LinearMap.id)
      (S.delta ∘ TensorProduct.map A.inc (G.room i.val))
      (T.delta ∘ TensorProduct.map LinearMap.id (G.room i.val)) := by
  obtain ⟨r,hr,hp⟩ := G.room_project h i
  exact A.summand _ r hr (by rw [hp]; exact S.blind_gain _ (k i).2)
end Gate
end LeanK6.Flag.TensorSlots

end

/-! The unique projection is applied to all n middle factors at once.
The exterior quotient need not split isometrically. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
variable {K : Type} [Field K]
    {V W U Z A : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z] [AddCommGroup A] [Module K A]
    {α : V ⊗[K] W → WithTop ℝ} {β : Z ⊗[K] W → WithTop ℝ}
    {γ : U ⊗[K] W → WithTop ℝ}
variable {w : AddValuation K (WithTop ℝ)} {c : ℝ}
    {old new : U → WithTop ℝ}

namespace Present

theorem projective (ha : IsNorm w α)
    (q : V →ₗ[K] Z) (hq : IsQuotient (TensorProduct.map q (@LinearMap.id K W _ _ _)) α β)
    (j : A →ₗ[K] W) (r : W →ₗ[K] A) (hr : r.comp j = LinearMap.id)
    (h : Gain (-c) α α (TensorProduct.map LinearMap.id (j.comp r)))
    (F : Z ⊗[K] A →ₗ[K] U)
    (ho : IsQuotient F (β ∘ TensorProduct.map LinearMap.id j) old)
    (hn : IsQuotient (F.comp (TensorProduct.map q LinearMap.id))
      (α ∘ TensorProduct.map LinearMap.id j) new) :
    Nonempty (TopProjection w c α (LinearMap.range j) old new) := by
  let Q := TensorProduct.map q (@LinearMap.id K W _ _ _)
  let J := TensorProduct.map (@LinearMap.id K Z _ _ _) j
  let T := TensorProduct.map (@LinearMap.id K V _ _ _) j
  let G := F.comp (TensorProduct.map q r)
  let P := (LinearMap.range J).comap Q
  let B := LinearMap.range (subR (LinearMap.range j) V)
  let π := G.comp P.subtype
  let π' := G.comp (P ⊓ B).subtype
  have rhs (x : V ⊗[K] W) (y : Z ⊗[K] A) (hx : Q x = J y) : G x = F y := by
    have hh := congrArg (TensorProduct.map (@LinearMap.id K Z _ _ _) r) hx
    simp only [Q,J,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id,hr,TensorProduct.map_id,
      LinearMap.id_apply] at hh
    rw [LinearMap.comp_apply,hh]
  have source : IsQuotient π (α ∘ P.subtype) old := by
    intro u
    constructor
    · rintro x rfl
      obtain ⟨y,hy⟩ := (show Q x ∈ LinearMap.range J from x.property)
      rw [show π x = F y from rhs _ _ hy.symm]
      exact (hq.le x).trans ((congrArg β hy.symm).le.trans (ho.le y))
    · obtain ⟨y,hy,he⟩ := (ho u).2
      obtain ⟨x,hx,hv⟩ := (hq (J y)).2
      exact ⟨⟨x,show Q x ∈ LinearMap.range J from ⟨y,hx.symm⟩⟩,
        (rhs _ _ hx).trans hy,hv.trans he⟩
  have inner (x : V ⊗[K] A) : Q (T x) = J (TensorProduct.map q LinearMap.id x) := by
    simp only [Q,T,J,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
  have actual (x : V ⊗[K] A) : T x ∈ P ⊓ B := by
    refine ⟨show Q (T x) ∈ LinearMap.range J from ⟨_,(inner x).symm⟩,
      TensorProduct.map LinearMap.id j.rangeRestrict x,?_⟩
    rw [subR,TensorProduct.map_map,LinearMap.id_comp]
    rfl
  let f := TensorProduct.map (@LinearMap.id K V _ _ _) (j.comp r)
  have fixes (x : V ⊗[K] W) (hx : x ∈ B) : f x = x := by
    obtain ⟨z,rfl⟩ := hx
    apply middle_fixed (LinearMap.range j) (j.comp r)
    rintro y ⟨a,rfl⟩
    exact congrArg j (LinearMap.congr_fun hr a)
  have via (x : V ⊗[K] W) : T (TensorProduct.map LinearMap.id r x) = f x := by
    unfold T; rw [TensorProduct.map_map,LinearMap.id_comp]
  have target : IsQuotient π' (α ∘ (P ⊓ B).subtype) new := by
    intro u
    constructor
    · rintro x rfl
      let z := TensorProduct.map LinearMap.id r x.val
      have eq : T z = x := (via _).trans (fixes x x.property.2)
      change α x.val ≤ new (G x.val)
      rw [← eq,rhs _ _ (inner z)]
      exact hn.le z
    · obtain ⟨x,hx,he⟩ := (hn u).2
      exact ⟨⟨T x,actual x⟩,(rhs _ _ (inner x)).trans hx,he⟩
  have lands (x : P) : f x ∈ P ⊓ B := (via x).symm ▸ actual _
  have maps (x : P) : π' ⟨f x,lands x⟩ = π x := by
    change G (f x) = G x
    simp only [G,f,LinearMap.comp_apply,TensorProduct.map_map,LinearMap.comp_id,
      ← LinearMap.comp_assoc,hr,LinearMap.id_comp]
  exact ⟨⟨P,π,source,target,.bySquare ha P _ π π' source target f h lands maps⟩⟩
end Present

end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 53000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    [Nonempty B] {q : Matrix B P K} {g : Matrix P B K} {hg : q * g = 1}
    {E F D J : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    {n : ℕ} {ρ : ℝ}
namespace Gate
variable (G : Gate hg n ρ E F D J)
    {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
variable {w : AddValuation K (WithTop ℝ)} [FiniteDimensional K E] [FiniteDimensional K F]
    [FiniteDimensional K D] [FiniteDimensional K J]
    (S : Stage w E F)
open Letter LeanK6.Flag
local notation "t" => G.letter

open LeanK6.PartialTrace
variable {X : Type*} {Z : Aux K X P} {c : ℝ}

abbrev Thin (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) := Word K D J ((site hg).power i).U

abbrev Thick (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) := Word K D J ((site hg).power i).V

def border (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) : Thin D J hg i →ₗ[K] Thick D J hg i :=
  inside D J ((site hg).power i).j

theorem border_mono (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) (i : ℕ) : Function.Injective (border D J hg i) :=
  inside_mono D J _ ((site hg).power i).mono

abbrev Weight (D J : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    (hg : q * g = 1) := ∀ i : ℕ, S.Out ⊗[K] Thick D J hg i → WithTop ℝ

def piece (a : Weight S D J hg) (i : ℕ) (f : U →ₗ[K] S.Out) :
    U ⊗[K] Thin D J hg i → WithTop ℝ :=
  a i ∘ TensorProduct.map f (border D J hg i)

theorem piece_norm (a : Weight S D J hg) (i : ℕ) (ha : IsNorm w (a i))
    (f : U →ₗ[K] S.Out) (hf : Function.Injective f) :
    IsNorm w (piece S a i f) :=
  ha.pullback _ (tensor_inj hf (border_mono D J hg i))

def cutstep (D J U : Type) [AddCommGroup D] [Module K D] [AddCommGroup J] [Module K J]
    [AddCommGroup U] [Module K U] (hg : q * g = 1) (i : ℕ) :
    U ⊗[K] Thin D J hg (i+1) →ₗ[K] U ⊗[K] Thin D J hg i :=
  TensorProduct.map LinearMap.id (inside D J (dropOne hg i))

structure Rules (G : Gate hg n ρ E F D J) (S : Stage w E F) (Z : Aux K X P) (c : ℝ) (a : Weight S D J hg) : Prop where
  law : ∀ i, IsNorm w (a i)
  visible : ∀ i < n, a (i+1) = S.delta ∘ TensorProduct.map LinearMap.id (G.room i)
  up : ∀ i < n, Gain 0 (a i) (a (i+1))
    (TensorProduct.map LinearMap.id (inside D J (joinAt hg i)))
  lift : ∃ r : Thick D J hg n →ₗ[K] Thin D J hg n,
    r.comp (border D J hg n) = LinearMap.id ∧
    Gain (-c) (a n) (a n) (TensorProduct.map LinearMap.id ((border D J hg n).comp r))
  bend : ∀ i < n, Nonempty (Bend Z q K K (piece S a (i+1) LinearMap.id)
    (piece S a i LinearMap.id) (cutstep D J S.Out hg i))

def window (i : ℕ) : S.Out ⊗[K] Thick D J hg (i+1) → WithTop ℝ :=
  S.delta ∘ TensorProduct.map LinearMap.id (G.room i)

def level (a₀ : (t).Y S → WithTop ℝ) (i : ℕ) : Space S D J ((site hg).power i).U → WithTop ℝ :=
  Tower.level ((t).shift S) a₀ ((t).restricted S) i

theorem level_succ (a₀ : (t).Y S → WithTop ℝ) (i : ℕ)
    (x : S.Out ⊗[K] Thin D J hg (i+1)) :
    G.level S a₀ (i+1) (deck S D J _ x) =
    G.window S i (TensorProduct.map LinearMap.id (border D J hg (i+1)) x) :=
  congrArg S.a (LinearMap.congr_fun (G.shift_eq S i) x)

theorem insert_see (i : ℕ) (x : S.Out ⊗[K] Thin D J hg i) :
    (t).restricted S i (ins K P (Letter.L S D) ((t).R S i) (deck S D J _ x)) =
      G.window S i (TensorProduct.map LinearMap.id
        ((inside D J (joinAt hg i)).comp (border D J hg i)) x) := by
  rw [border,inside_comp]
  exact congrArg S.a (LinearMap.congr_fun (G.insert_eq S i) x)

end Gate
end LeanK6.Flag.TensorSlots

end
