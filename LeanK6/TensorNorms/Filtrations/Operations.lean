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

public import LeanK6.TensorNorms.Filtrations.Rules

@[expose] public section

/-! Bending survives restriction of the external numerator. -/
noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.PartialTrace Module
open scoped TensorProduct
variable {K P B : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
    {q : Matrix B P K} {X : Type*} {Z : Aux K X P}
    {L R A Y V W : Type} [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [AddCommGroup A] [Module K A] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {a : V → WithTop ℝ} {b : W → WithTop ℝ} {f : V →ₗ[K] W}

def Bend.along (D : Bend Z q L R a b f) (s : A →ₗ[K] V) (t : Y →ₗ[K] W) (g : A →ₗ[K] Y)
    (h : f.comp s = t.comp g) :
    Bend Z q L R (a ∘ s) (b ∘ t) g where
  label := D.label
  test := D.test
  before x := D.before (s x)
  after y := D.after (t y)
  compatible x j := (D.compatible (s x) j).trans
    (congrArg (fun z => D.after z j) (LinearMap.congr_fun h x))
  admissiblePair x := D.admissiblePair (s x)
  admissibleRow y := D.admissibleRow (t y)
  zero := D.zero
  isoPair x := D.isoPair (s x)
  isoRow y := D.isoRow (t y)

theorem pass_gain {c : ℝ} {r : A → WithTop ℝ} {s : Y → WithTop ℝ}
    (h : LeanK6.Flag.Gain c a b f) (i : A →ₗ[K] V) (j : Y →ₗ[K] W) (g : A →ₗ[K] Y)
    (eq : f.comp i = j.comp g)
    (ha : a ∘ i = r) (hb : b ∘ j = s) :
    LeanK6.Flag.Gain c r s g := by
  subst r s
  intro x
  exact (h (i x)).trans_eq (congrArg b (LinearMap.congr_fun eq x))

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
variable {S T : Stage w E F} {G : Gate hg n ρ E F D J} {a : Weight S D J hg}
    (H : G.Rules S Z c a)
    (A : Present K (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta)
    (h : G.Spans) (k : G.letter.Integral S)
namespace Rules
local notation "t₁" => letter G

omit [FiniteDimensional K D] [FiniteDimensional K J] in
theorem piece_pre (i : ℕ) :
    piece S a i LinearMap.id ∘ TensorProduct.map A.inc LinearMap.id = piece S a i A.inc := by
  funext x
  simp only [piece,Function.comp_apply,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]

include H in
omit [FiniteDimensional K D] [FiniteDimensional K J] in
theorem bendStep (i : ℕ) (hi : i < n) :
    Nonempty (Bend Z q K K (piece S a (i+1) A.inc) (piece S a i A.inc)
      (cutstep D J A.E hg i)) := by
  obtain ⟨b⟩ := H.bend i hi
  rw [← piece_pre A,← piece_pre A]
  refine ⟨b.along _ _ _ ?_⟩
  rw [cutstep,cutstep,← TensorProduct.map_comp,← TensorProduct.map_comp,
    LinearMap.comp_id,LinearMap.comp_id,LinearMap.id_comp,LinearMap.id_comp]

include H in
theorem contraction (i : ℕ) (hi : i < n)
    {y z : Space T D J K → WithTop ℝ}
    (hy : IsQuotient (exitMap T D J hg (i+1) A.q) (piece S a (i+1) A.inc) y)
    (hz : IsQuotient (exitMap T D J hg i A.q) (piece S a i A.inc) z) :
    Contraction Z q w y z := by
  let : FiniteDimensional K A.E := Module.Finite.of_injective A.inc A.mono
  obtain ⟨b⟩ := H.bendStep A i hi
  rw [exit_succ] at hy
  exact Contraction.byBend (piece_norm S _ _ (H.law (i+1)) _ A.mono) b _ hy hz

omit [FiniteDimensional K D] [FiniteDimensional K J] in
theorem projectGain (r : Thick D J hg n →ₗ[K] Thin D J hg n)
    (hr : Gain (-c) (a n) (a n) (TensorProduct.map LinearMap.id ((border D J hg n).comp r))) :
    Gain (-c) (a n ∘ TensorProduct.map A.inc LinearMap.id)
      (a n ∘ TensorProduct.map A.inc LinearMap.id)
      (TensorProduct.map LinearMap.id ((border D J hg n).comp r)) := by
  refine pass_gain hr (TensorProduct.map A.inc LinearMap.id) (TensorProduct.map A.inc LinearMap.id) _
    ?_ rfl rfl
  rw [← TensorProduct.map_comp,← TensorProduct.map_comp,LinearMap.comp_id,
    LinearMap.comp_id,LinearMap.id_comp,LinearMap.id_comp]

end Rules
end Gate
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
variable {S T : Stage w E F} {G : Gate hg n ρ E F D J} {a : Weight S D J hg}
    (H : G.Rules S Z c a)
    (A : Present K (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta)
    (h : G.Spans) (k : G.letter.Integral S)
namespace Rules
local notation "t₁" => letter G
include H h k in
theorem full (i : ℕ) (hi : i < n) :
    IsQuotient (TensorProduct.map A.q LinearMap.id)
      (a (i+1) ∘ TensorProduct.map A.inc LinearMap.id) (G.window T i) := by
  have act := G.veneer S h k A ⟨i,hi⟩
  rw [H.visible i hi]
  have e : (S.delta ∘ TensorProduct.map LinearMap.id (G.room i)) ∘
      TensorProduct.map A.inc LinearMap.id = S.delta ∘ TensorProduct.map A.inc (G.room i) := by
    funext x
    simp only [Function.comp_apply,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
  rw [e]
  exact act

variable {γ : Space T D J K → WithTop ℝ}
    (hz : IsQuotient (exitMap T D J hg 0 A.q) (piece S a 0 A.inc) γ)

include H h k hz in
theorem raiseLevel (i : ℕ) (hi : i ≤ n) (x : T.Out ⊗[K] Thin D J hg i) :
    ∃ y : A.E ⊗[K] Thick D J hg i, TensorProduct.map A.q LinearMap.id y =
      TensorProduct.map LinearMap.id (border D J hg i) x ∧
      a i (TensorProduct.map A.inc LinearMap.id y) = G.level T γ i (deck T D J _ x) := by
  cases i with
  | zero =>
    obtain ⟨y,hy,he⟩ := (hz (deck T D J K x)).2
    have hx : TensorProduct.map A.q (inside D J (foldAll hg 0)) y = x :=
      (deck T D J K).injective hy
    have e : TensorProduct.map A.q LinearMap.id y = x := by
      have hh : inside D J (foldAll hg 0) = LinearMap.id := inside_id (K := K) D J K
      rw [hh] at hx
      exact hx
    refine ⟨TensorProduct.map LinearMap.id (border D J hg 0) y,?_,?_⟩
    · rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
      rw [← e,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
    · rw [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
      exact he
  | succ i =>
    obtain ⟨y,hy,he⟩ := ((H.full A h k i hi)
      (TensorProduct.map LinearMap.id (border D J hg (i+1)) x)).2
    exact ⟨y,hy,he.trans (G.level_succ T γ i x).symm⟩

include H h k hz in
theorem insertion (i : ℕ) (hi : i < n) : Gain 0 (G.level T γ i)
    ((t₁).restricted T i) (ins K P (L T D) ((t₁).R T i)) := by
  intro z
  obtain ⟨x,rfl⟩ := (deck T D J ((site hg).power i).U).surjective z
  obtain ⟨y,hy,he⟩ := H.raiseLevel A h k hz i hi.le x
  refine le_trans ?_ (G.insert_see T i x).symm.le
  rw [← he]
  let u := TensorProduct.map (@LinearMap.id K A.E _ _ _) (inside D J (joinAt hg i)) y
  have hq := (H.full A h k i hi).le u
  have e : TensorProduct.map A.q LinearMap.id u =
      TensorProduct.map LinearMap.id ((inside D J (joinAt hg i)).comp (border D J hg i)) x := by
    have ey := congrArg (TensorProduct.map (@LinearMap.id K T.Out _ _ _) (inside D J (joinAt hg i))) hy
    simp only [u,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp] at ey ⊢
    exact ey
  rw [e] at hq
  refine (H.up i hi _).trans (le_trans (le_of_eq ?_) hq)
  simp only [u,Function.comp_apply,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]

end Rules
end Gate
end LeanK6.Flag.TensorSlots

end

noncomputable section
set_option maxHeartbeats 220000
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

local notation "esc" => Tower.π (Letter.shift (letter G) S) (Letter.L S D)

omit [FiniteDimensional K D] [FiniteDimensional K J] in
theorem passthrough (f : U →ₗ[K] V) (l : S.A.columns) (r : S.B.columns) (d : D) (x : U) (j : J) :
    deck S D J V (TensorProduct.map LinearMap.id (inside D J f)
      (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (d ⊗ₜ[K] (x ⊗ₜ[K] j)))) =
    (d ⊗ₜ[K] l) ⊗ₜ[K] ((f x ⊗ₜ[K] j) ⊗ₜ[K] r) := rfl

theorem transit (i : ℕ) :
    (G.dispatch S i).comp (deck S D J ((site hg).power (i+1)).U).toLinearMap =
      (deck S D J ((site hg).power i).U).toLinearMap.comp
        (TensorProduct.map LinearMap.id (inside D J (dropOne hg i))) := by
  apply on_pairs (U := (site hg).U) (V := ((site hg).power i).U)
  intro l r d x v j
  refine (G.dispatch_at S i (d ⊗ₜ[K] l) x v j r).trans ?_
  refine Eq.trans ?_ (passthrough S (dropOne hg i) l r d (x ⊗ₜ[K] v) j).symm
  erw [drop_at hg i x v]
  erw [← TensorProduct.smul_tmul',← TensorProduct.smul_tmul',TensorProduct.tmul_smul]

theorem exit_at (i : ℕ) (z : S.Out ⊗[K] Word K D J ((site hg).power i).U) :
    esc i (deck S D J ((site hg).power i).U z) =
      deck S D J K (TensorProduct.map LinearMap.id (inside D J (foldAll hg i)) z) := by
  induction i with
  | zero =>
    change deck S D J K z = deck S D J K (TensorProduct.map LinearMap.id (inside D J (@LinearMap.id K K _ _ _)) z)
    rw [inside_id,TensorProduct.map_id] <;> rfl
  | succ i ih =>
    have h := LinearMap.congr_fun (G.transit S i) z
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.coe_toLinearMap] at h
    change esc i (G.dispatch S i _) = _
    rw [h,ih,TensorProduct.map_map,LinearMap.id_comp,inside_comp,foldAll]

end Gate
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
variable {S T : Stage w E F} {G : Gate hg n ρ E F D J} {a : Weight S D J hg}
    (H : G.Rules S Z c a)
    (A : Present K (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta)
    (h : G.Spans) (k : G.letter.Integral S)
namespace Rules
local notation "t₁" => letter G

include H h k in
theorem branch (a₀ : Space T D J K → WithTop ℝ) (i : ℕ) (hi : i ≤ n) (hp : 0 < i) :
    ∃ β : T.Out ⊗[K] Thick D J hg i → WithTop ℝ,
      IsQuotient (TensorProduct.map A.q LinearMap.id)
        (a i ∘ TensorProduct.map A.inc LinearMap.id) β ∧
      ∀ x : T.Out ⊗[K] Thin D J hg i, G.level T a₀ i (deck T D J _ x) =
        β (TensorProduct.map LinearMap.id (border D J hg i) x) := by
  cases i with
  | zero => exact (lt_irrefl _ hp).elim
  | succ i => exact ⟨G.window T i,H.full A h k i hi,G.level_succ T a₀ i⟩

theorem exit_equals (G : Gate hg n ρ E F D J) (T : Stage w E F) (i : ℕ) :
    (Tower.π (G.letter.shift T) (L T D) i).comp (deck T D J ((site hg).power i).U).toLinearMap =
      exitMap T D J hg i LinearMap.id :=
  LinearMap.ext (G.exit_at T i)

theorem terminal (G : Gate hg n ρ E F D J) (T : Stage w E F) (a₀ : Space T D J K → WithTop ℝ)
    (β : T.Out ⊗[K] Thick D J hg n → WithTop ℝ)
    (he : ∀ x : T.Out ⊗[K] Thin D J hg n, G.level T a₀ n (deck T D J _ x) =
      β (TensorProduct.map LinearMap.id (border D J hg n) x))
    {top : Space T D J K → WithTop ℝ}
    (ht : IsQuotient (exitMap T D J hg n LinearMap.id)
      (β ∘ TensorProduct.map LinearMap.id (border D J hg n)) top) :
    IsQuotient (Tower.π (G.letter.shift T) (L T D) n) (G.level T a₀ n) top := by
  have hx : G.level T a₀ n ∘ deck T D J ((site hg).power n).U =
      β ∘ TensorProduct.map LinearMap.id (border D J hg n) := funext he
  erw [← Tower.push_equiv (deck T D J ((site hg).power n).U),exit_equals G T n,hx]
  exact ht

include H h k in
theorem launch (hn : 0 < n) (a₀ : Space T D J K → WithTop ℝ)
    (balls : ScalarBalls w) (sur : Function.Surjective w)
    {u : Space T D J K → WithTop ℝ}
    (hu : IsQuotient (exitMap T D J hg n A.q) (piece S a n A.inc) u) :
    ∃ top, IsQuotient (Tower.π ((t₁).shift T) (L T D) n) (G.level T a₀ n) top ∧
      Nonempty (TopProjection w c (a n ∘ TensorProduct.map A.inc LinearMap.id)
        (LinearMap.range (border D J hg n)) top u) := by
  let : FiniteDimensional K A.E := Module.Finite.of_injective A.inc A.mono
  obtain ⟨β,hβ,he⟩ := H.branch A h k a₀ n le_rfl hn
  have ha : IsNorm w (a n ∘ TensorProduct.map A.inc (@LinearMap.id K (Thick D J hg n) _ _ _)) :=
    (H.law n).pullback _ (tensor_inj A.mono Function.injective_id)
  have hr := (hβ.norm ha balls sur).pullback
    (TensorProduct.map (@LinearMap.id K T.Out _ _ _) (border D J hg n))
    (tensor_inj Function.injective_id (border_mono _ _ _ _))
  obtain ⟨top,_,ht⟩ := hr.quotient balls sur (exitMap T D J hg n LinearMap.id)
    (exit_onto T D J hg n _ Function.surjective_id)
  obtain ⟨r,hr,hg'⟩ := H.lift
  refine ⟨top,terminal G T a₀ β he ht,Present.projective ha A.q hβ _ r hr
    (projectGain A r hg') _ ht ?_⟩
  erw [← exit_outer T D J hg n A.q]
  have hx : (a n ∘ TensorProduct.map A.inc LinearMap.id) ∘
      TensorProduct.map LinearMap.id (border D J hg n) = piece S a n A.inc := by
    funext x
    simp only [piece,Function.comp_apply,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
  erw [hx]
  exact hu

end Rules
end Gate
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
variable {S T : Stage w E F} {G : Gate hg n ρ E F D J} {a : Weight S D J hg}
    (H : G.Rules S Z c a)
    (A : Present K (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta)
    (h : G.Spans) (k : G.letter.Integral S)
namespace Rules
local notation "t₁" => letter G

include H A h k in
theorem make (hn : 0 < n) (balls : ScalarBalls w) (sur : Function.Surjective w) :
    Nonempty (Letter.Operations Z c G.letter T) := by
  let : FiniteDimensional K A.E := Module.Finite.of_injective A.inc A.mono
  have obtainQ (i : ℕ) :
      ∃ u, IsNorm w u ∧ IsQuotient (exitMap T D J hg i A.q) (piece S a i A.inc) u :=
    (piece_norm S _ _ (H.law i) _ A.mono).quotient balls sur _
      (exit_onto T D J hg i _ A.onto)
  choose u hnorm hu using obtainQ
  obtain ⟨top,ht,⟨proj⟩⟩ := H.launch A h k hn (u 0) balls sur (hu n)
  refine ⟨{ a₀ := u 0
            norm := hnorm 0
            insert := H.insertion A h k (hu 0)
            top := top
            terminal := ht
            up := fun i => u (n-i)
            U := A.E
            V := Thick D J hg n
            δ := a n ∘ TensorProduct.map A.inc LinearMap.id
            part := LinearMap.range (border D J hg n)
            project := proj
            contract := ?_
            finish := by rw [Nat.sub_self] }⟩
  intro i
  have hi := i.isLt
  have e : n-i.val = n-(i.val+1)+1 := by omega
  rw [e]
  exact H.contraction A (n-(i.val+1)) (by omega) (hu _) (hu _)

include H h k in
theorem operations [Nontrivial (E ⊗[K] F)] (hn : 0 < n) (balls : ScalarBalls w)
    (sur : Function.Surjective w) (path : S.Path T) :
    Nonempty (Letter.Operations Z c G.letter T) := by
  obtain ⟨D⟩ := path.present
  exact H.make D h k hn balls sur
end Rules
end Gate
end LeanK6.Flag.TensorSlots

end
