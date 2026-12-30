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

public import LeanK6.TensorNorms.Filtrations.Braiding

@[expose] public section

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Power.Half.Double.Faithful.letter
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P

def relabel (F : Type) [Field F] {A B : Type} (e : A ≃ B) : (A → F) ≃ₗ[F] (B → F) where
  toFun x b := x (e.symm b)
  invFun x a := x (e a)
  left_inv x := by funext i; simp only [e.symm_apply_apply]
  right_inv x := by funext i; simp only [e.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_vec {F A B : Type} [Field F] [Fintype A] [DecidableEq B]
    (e : A ≃ B) (x : A → F) :
    perm F e *ᵥ x = relabel F e x := by
  classical
  ext b
  simp [Matrix.mulVec,dotProduct,perm,relabel,← Equiv.symm_apply_eq e]

theorem paired_vec {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (f : Matrix C A F) (g : Matrix D B F) (x : (A → F) ⊗[F] (B → F)) :
    (f ⊗ₖ g) *ᵥ (Cross.coord F A B x) =
      Cross.coord F C D (TensorProduct.map f.mulVecLin g.mulVecLin x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add,map_add,map_add,Matrix.mulVec_add,h,k]
  | tmul v w => exact Regular.kronecker_vector _ _ _ _

namespace Support
omit [∀ j, NeZero (d j)]
section
variable {u : Form b hb U} {v : Form b hb V} {z : Form b hb Z} {w : Form b hb W}
    {a : Matrix V.V U.V (Local p)} {c : Matrix W.V Z.V (Local p)}
    {l : Matrix U.V V.V (Local p)}

theorem act (ha : M.Support u v a) (x : U.V → K) :
    M.alpha u x ≤ M.alpha v (a *ᵥ x) := by
  obtain ⟨hf,hc⟩ := ha
  exact le_trans (by simpa using add_le_add_right hc (M.alpha u x) |>.trans_eq (add_comm _ _))
    (M.alpha_action u v ⟨a,hf⟩ x)

theorem iso (ha : M.Support u v a) (hl : M.Support v u l) (eq : l * a = 1)
    (x : U.V → K) : M.alpha v (a *ᵥ x) = M.alpha u x := by
  refine le_antisymm ?_ (ha.act x)
  exact (hl.act _).trans_eq (congrArg (M.alpha u)
    ((Matrix.mulVec_mulVec x l a).trans
      ((congrArg (fun m : Matrix U.V U.V K => m *ᵥ x) eq).trans (Matrix.one_mulVec x))))

theorem rename {e : U.V ≃ V.V} (ha : M.Support u v (perm K e))
    (hl : M.Support v u (perm K e.symm)) (x : U.V → K) :
    M.alpha v (relabel K e x) = M.alpha u x := by
  refine le_antisymm ?_ ?_
  · have h := hl.act (relabel K e x)
    rw [relabel_vec] at h
    exact h.trans_eq (congrArg (M.alpha u) ((relabel K e).symm_apply_apply x))
  · simpa only [relabel_vec] using ha.act x

end
end Support
end LeanK6.Power.Half.Double.Forgotten

end

/-! A single exterior subquotient presents a sequence of simultaneous
restrictions and quotient norms, uniformly in the middle summand. -/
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

structure Present (K : Type) [Field K] {V W Z : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    (α : V ⊗[K] W → WithTop ℝ) (β : Z ⊗[K] W → WithTop ℝ) where
  E : Type
  [g : AddCommGroup E]
  [m : Module K E]
  inc : E →ₗ[K] V
  mono : Function.Injective inc
  q : E →ₗ[K] Z
  onto : Function.Surjective q
  value : IsQuotient (TensorProduct.map q LinearMap.id) (α ∘ TensorProduct.map inc LinearMap.id) β

attribute [instance] Present.g Present.m

namespace Present
variable (D : Present K α β)

def first (α : V ⊗[K] W → WithTop ℝ) : Present K α α where
  E := V
  inc := LinearMap.id
  mono := Function.injective_id
  q := LinearMap.id
  onto := Function.surjective_id
  value := by
    intro y
    rw [TensorProduct.map_id]
    exact ⟨by rintro x rfl; exact le_rfl,⟨y,rfl,rfl⟩⟩

def push (p : Z →ₗ[K] U) (sur : Function.Surjective p)
    (hq : IsQuotient (TensorProduct.map p LinearMap.id) β γ) : Present K α γ where
  E := D.E
  inc := D.inc
  mono := D.mono
  q := p.comp D.q
  onto := sur.comp D.onto
  value := by
    have h := push_push D.value hq
    rwa [← TensorProduct.map_comp,LinearMap.id_comp] at h

include D in
theorem pull (j : U →ₗ[K] Z) (inj : Function.Injective j) :
    Nonempty (Present K α (β ∘ TensorProduct.map j LinearMap.id)) := by
  obtain ⟨d,hd⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨r,hr⟩ := D.q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.onto)
  have hj (x) : d (j x) = x := LinearMap.congr_fun hd x
  have hq (x) : D.q (r x) = x := LinearMap.congr_fun hr x
  let P := (LinearMap.range j).comap D.q
  let π := (d.comp D.q).comp P.subtype
  have comm : j.comp π = D.q.comp P.subtype := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z,hz⟩ := (show D.q x ∈ LinearMap.range j from x.property)
    change j (d (D.q x)) = D.q x
    rw [← hz,hj]
  have onto : Function.Surjective π := fun u => by
    let x : P := ⟨r (j u),show D.q (r (j u)) ∈ LinearMap.range j from ⟨u,(hq _).symm⟩⟩
    exact ⟨x,inj ((LinearMap.congr_fun comm x).trans (hq _))⟩
  refine ⟨⟨P,D.inc.comp P.subtype,D.mono.comp P.subtype_injective,π,onto,?_⟩⟩
  intro y
  constructor
  · rintro x rfl
    simp only [Function.comp_apply,TensorProduct.map_map,LinearMap.id_comp,comm]
    have h := D.value.le (TensorProduct.map P.subtype LinearMap.id x)
    simpa only [Function.comp_apply,TensorProduct.map_map,LinearMap.id_comp] using h
  · obtain ⟨x,hx,he⟩ := (D.value (TensorProduct.map j LinearMap.id y)).2
    let f := LinearMap.id - r.comp D.q + r.comp ((j.comp d).comp D.q)
    have hf (a) : f a ∈ P := by
      change D.q (a - r (D.q a) + r (j (d (D.q a)))) ∈ LinearMap.range j
      rw [map_add,map_sub,hq,hq,sub_self,zero_add]
      exact LinearMap.mem_range_self _ _
    let m := f.codRestrict P hf
    have pm : P.subtype.comp m = f := rfl
    have back : TensorProduct.map P.subtype LinearMap.id (TensorProduct.map m LinearMap.id x) = x := by
      rw [TensorProduct.map_map,LinearMap.id_comp,pm]
      have f' : f = LinearMap.id + (r.comp (j.comp d - LinearMap.id)).comp D.q := by
        ext z; simp [f,sub_eq_neg_add,add_comm,add_left_comm]
      rw [f',TensorProduct.map_add_left,LinearMap.add_apply,TensorProduct.map_id,LinearMap.id_apply]
      have q' : TensorProduct.map ((r.comp (j.comp d - LinearMap.id)).comp D.q) LinearMap.id x =
          TensorProduct.map (r.comp (j.comp d - LinearMap.id)) LinearMap.id
            (TensorProduct.map D.q LinearMap.id x) := by
        rw [TensorProduct.map_map,LinearMap.id_comp]
      rw [q',hx,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_assoc,
        LinearMap.sub_comp,LinearMap.comp_assoc,hd,LinearMap.id_comp,LinearMap.comp_id,sub_self,
        LinearMap.comp_zero,TensorProduct.map_zero_left,LinearMap.zero_apply,add_zero]
    refine ⟨TensorProduct.map m LinearMap.id x,?_,?_⟩
    · have ji : Function.Injective (TensorProduct.map j (@LinearMap.id K W _ _ _)) :=
        Function.LeftInverse.injective (g := TensorProduct.map d LinearMap.id)
          (tensor_inverse _ _ _ _ hj (fun _ => rfl))
      apply ji
      rw [TensorProduct.map_map,LinearMap.id_comp,comm,← hx]
      have aux := congrArg (TensorProduct.map D.q (@LinearMap.id K W _ _ _)) back
      rwa [TensorProduct.map_map,LinearMap.id_comp] at aux
    · change α (TensorProduct.map (D.inc.comp P.subtype) LinearMap.id _) = _
      rw [← show TensorProduct.map D.inc LinearMap.id ∘ₗ
          TensorProduct.map P.subtype (@LinearMap.id K W _ _ _) =
          TensorProduct.map (D.inc.comp P.subtype) LinearMap.id by
            rw [← TensorProduct.map_comp,LinearMap.id_comp], LinearMap.comp_apply,back]
      exact he

end Present
end LeanK6.Flag.TensorSlots

end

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
namespace Present

def slice (V : Type) [AddCommGroup V] [Module K V] (f : Dual K W) : V ⊗[K] W →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem slice_apply (f : Dual K W) (v : V) (w : W) : slice V f (v ⊗ₜ[K] w) = f w • v :=
  by simp [slice]

theorem inj [Nontrivial W] (p : V →ₗ[K] Z)
    (h : Function.Injective (TensorProduct.map p (@LinearMap.id K W _ _ _))) :
    Function.Injective p := by
  let b := Module.Free.chooseBasis K W
  obtain ⟨i⟩ := b.index_nonempty
  intro x y he
  have eq : x ⊗ₜ[K] b i = y ⊗ₜ[K] b i := h (by simp [he])
  simpa only [slice_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,one_smul]
    using congrArg (slice V (b.coord i)) eq

theorem onto_map [Nontrivial W] (p : V →ₗ[K] Z)
    (h : Function.Surjective (TensorProduct.map p (@LinearMap.id K W _ _ _))) :
    Function.Surjective p := by
  let b := Module.Free.chooseBasis K W
  obtain ⟨i⟩ := b.index_nonempty
  intro z
  obtain ⟨x,hx⟩ := h (z ⊗ₜ[K] b i)
  refine ⟨slice V (b.coord i) x,?_⟩
  have eq : p.comp (slice V (b.coord i)) =
      (slice Z (b.coord i)).comp (TensorProduct.map p LinearMap.id) := by
    ext a t; simp [slice_apply]
  have hh := LinearMap.congr_fun eq x
  simpa only [LinearMap.comp_apply,hx,slice_apply,Basis.coord_apply,Basis.repr_self,
    Finsupp.single_eq_same,one_smul] using hh

variable (D : Present K α β)

theorem summand (j : A →ₗ[K] W) (r : W →ₗ[K] A) (hr : r.comp j = LinearMap.id)
    (h : ∀ x, α x ≤ α (TensorProduct.map LinearMap.id (j.comp r) x)) :
    IsQuotient (TensorProduct.map D.q (@LinearMap.id K A _ _ _))
      (α ∘ TensorProduct.map D.inc j) (β ∘ TensorProduct.map LinearMap.id j) := by
  intro y
  constructor
  · rintro x rfl
    have hh := D.value.le (TensorProduct.map LinearMap.id j x)
    simpa only [Function.comp_apply,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
      using hh
  · obtain ⟨x,hx,he⟩ := (D.value (TensorProduct.map LinearMap.id j y)).2
    refine ⟨TensorProduct.map LinearMap.id r x,?_,le_antisymm ?_ ?_⟩
    · have hh := congrArg (TensorProduct.map LinearMap.id r) hx
      rw [TensorProduct.map_map,TensorProduct.map_map,hr,LinearMap.id_comp,LinearMap.id_comp,
        LinearMap.comp_id,TensorProduct.map_id,LinearMap.id_apply] at hh
      rwa [TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp]
    · have hh := D.value.le (TensorProduct.map LinearMap.id (j.comp r) x)
      have co : TensorProduct.map D.q (j.comp r) x = TensorProduct.map LinearMap.id j y := by
        have h' := congrArg (TensorProduct.map LinearMap.id (j.comp r)) hx
        simp only [TensorProduct.map_map,LinearMap.comp_assoc,hr,LinearMap.id_comp,LinearMap.comp_id] at h'
        exact h'
      simpa only [Function.comp_apply,TensorProduct.map_map,LinearMap.comp_id,LinearMap.id_comp,co]
        using hh
    · rw [Function.comp_apply,← he]
      simpa only [Function.comp_apply,TensorProduct.map_map,LinearMap.id_comp,LinearMap.comp_id]
        using h (TensorProduct.map D.inc LinearMap.id x)

end Present
end LeanK6.Flag.TensorSlots

end

set_option synthInstance.maxSize 8192
noncomputable section
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct
attribute [local instance] tpFinite
namespace Stage
variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
    {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K E] [FiniteDimensional K F]
    {S T U : Stage w E F}

structure Cell (K : Type) [Field K] where
  V : Type
  [g : AddCommGroup V]
  [m : Module K V]
  [d : FiniteDimensional K V]
attribute [instance] Cell.g Cell.m Cell.d

def cell (S : Stage w E F) : Cell K := ⟨S.A.columns ⊗[K] S.B.columns⟩
abbrev Out (S : Stage w E F) := S.cell.V

def split (S : Stage w E F) : S.Out ≃ₗ[K] S.A.columns ⊗[K] S.B.columns :=
  LinearEquiv.refl _ _

def fold (S : Stage w E F) : S.Out ⊗[K] (E ⊗[K] F) ≃ₗ[K] S.V ⊗[K] S.W :=
  (TensorProduct.comm K _ _).trans ((TensorProduct.congr (LinearEquiv.refl K _) S.split).trans
    ((TensorProduct.tensorTensorTensorComm K E F _ _).trans S.display))

theorem fold_apply (S : Stage w E F) (l : S.A.columns) (r : S.B.columns) (x : E) (y : F) :
    S.fold (S.split.symm (l ⊗ₜ[K] r) ⊗ₜ[K] (x ⊗ₜ[K] y)) = l.val x ⊗ₜ[K] r.val y := rfl

def delta (S : Stage w E F) : S.Out ⊗[K] (E ⊗[K] F) → WithTop ℝ := S.a ∘ S.fold

namespace Arrow
variable (j : Arrow S T)
def leftMap : S.A.columns →ₗ[K] T.A.columns where
  toFun x := ⟨j.l.comp x.val,by
    intro f a
    rw [LinearMap.comp_apply,j.left,x.property,LinearMap.comp_apply]⟩
  map_add' x y := Subtype.ext <| LinearMap.ext fun a => j.l.map_add _ _
  map_smul' c x := Subtype.ext <| LinearMap.ext fun a => j.l.map_smul _ _

def rightMap : S.B.columns →ₗ[K] T.B.columns where
  toFun x := ⟨j.r.comp x.val,by
    intro f a
    rw [LinearMap.comp_apply,j.right,x.property,LinearMap.comp_apply]⟩
  map_add' x y := Subtype.ext <| LinearMap.ext fun a => j.r.map_add _ _
  map_smul' c x := Subtype.ext <| LinearMap.ext fun a => j.r.map_smul _ _

def out : S.Out →ₗ[K] T.Out :=
  T.split.symm.toLinearMap.comp ((TensorProduct.map j.leftMap j.rightMap).comp S.split.toLinearMap)

theorem square (x : S.Out ⊗[K] (E ⊗[K] F)) :
    T.fold (TensorProduct.map j.out LinearMap.id x) = j.op (S.fold x) := by
  suffices T.fold.toLinearMap.comp (TensorProduct.map j.out LinearMap.id) =
      j.op.comp S.fold.toLinearMap from LinearMap.congr_fun this x
  apply TensorProduct.ext'
  intro a x
  obtain ⟨l,rfl⟩ := S.split.symm.surjective a
  induction l using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add,TensorProduct.add_tmul,a,b]
  | tmul a b =>
    induction x using TensorProduct.inductionOn with
    | add _ _ c d => simp only [map_add,TensorProduct.tmul_add,c,d]
    | tmul c d => rfl

theorem delta_quot (h : IsQuotient j.op S.a T.a) :
    IsQuotient (K := K) (TensorProduct.map j.out (@LinearMap.id K (E ⊗[K] F) _ _ _)) S.delta T.delta := by
  intro y
  constructor
  · rintro x rfl
    simp only [delta,Function.comp_apply,j.square]
    exact h.le _
  · obtain ⟨x,hx,he⟩ := (h (T.fold y)).2
    refine ⟨S.fold.symm x,T.fold.injective ?_,?_⟩
    · rw [j.square,LinearEquiv.apply_symm_apply,hx]
    · rw [delta,Function.comp_apply,LinearEquiv.apply_symm_apply,he]; rfl

end Arrow
theorem Path.present [Nontrivial (E ⊗[K] F)] (h : S.Path T) :
    Nonempty (Present K (V := S.Out) (W := E ⊗[K] F) (Z := T.Out) S.delta T.delta) := by
  induction h with
  | here => exact ⟨Present.first (K := K) (W := E ⊗[K] F) (V := _) _⟩
  | @pull T U _ j inj _ _ a ih =>
    obtain ⟨D⟩ := ih
    have m : Function.Injective (TensorProduct.map j.out (@LinearMap.id K (E ⊗[K] F) _ _ _)) := by
      intro x y he; apply U.fold.injective; apply inj
      rw [← j.square,← j.square,he]
    have eq : T.delta ∘ TensorProduct.map j.out (@LinearMap.id K (E ⊗[K] F) _ _ _) = U.delta := by
      funext x
      simp only [delta,Function.comp_apply,j.square,← a]
    rw [← eq]
    exact D.pull j.out (Present.inj (W := E ⊗[K] F) j.out m)
  | push _ j _ _ a ih =>
    obtain ⟨D⟩ := ih
    exact ⟨D.push j.out (Present.onto_map (W := E ⊗[K] F) j.out (j.delta_quot a).surjective) (j.delta_quot a)⟩

end Stage
end LeanK6.Flag.TensorSlots

end

/-! Column frames on an uncut stage. Left and right boundary coordinates
are kept explicitly when a slot is shrunk. -/
noncomputable section
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
attribute [local instance] tpFinite
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {M : Forgotten b hb}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Faithful.letter b hb
local notation "𝒢" => (Form.atom (Faithful.letter b hb) : Form b hb (Faithful.letter b hb))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
local notation "nil₀" => Letter.empty b hb (read_valid b hb)
local notation "cc" => Cross.coord K

theorem perm_equiv {F A B : Type} [Field F] [Fintype A] [DecidableEq B] [DecidableEq A]
    (e : A ≃ B) : (perm F e).mulVecLin = (relabel F e).toLinearMap :=
  LinearMap.ext (relabel_vec e)

theorem perm_pair {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (e : A ≃ B) (f : C ≃ D) :
    perm F e ⊗ₖ perm F f = perm F (Equiv.prodCongr e f) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,perm,Equiv.prodCongr_apply]
  simp [Prod.ext_iff,mul_ite,ite_and]
  split_ifs <;> simp_all

theorem perm_tmul {F A B C D : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (e : A ≃ B) (f : C ≃ D) (x : (A → F) ⊗[F] (C → F)) :
    relabel F (Equiv.prodCongr e f) (Cross.coord F A C x) =
      Cross.coord F B D (TensorProduct.congr (relabel F e) (relabel F f) x) := by
  have h := paired_vec (perm F e) (perm F f) x
  rw [perm_pair,relabel_vec,perm_equiv,perm_equiv] at h
  exact h

theorem Support.rename_pair {u : Form b hb U} {v : Form b hb V}
    {z : Form b hb Z} {w : Form b hb W} {e : U.V ≃ V.V} {f : Z.V ≃ W.V}
    (hu : M.Support u v (perm K e)) (hv : M.Support v u (perm K e.symm))
    (hz : M.Support z w (perm K f)) (hw : M.Support w z (perm K f.symm))
    (x : (U.V → K) ⊗[K] (Z.V → K)) :
    M.alpha (v.tensor w) (cc V.V W.V (TensorProduct.congr (relabel K e) (relabel K f) x)) =
      M.alpha (u.tensor z) (cc U.V Z.V x) := by
  have h := hu.place hz
  have k := hv.place hw
  rw [perm_pair] at h k
  rw [← perm_tmul]
  exact h.rename k _

structure Scene (M : Forgotten b hb) (u : Form b hb U) (v : Form b hb V)
    (S : Stage (ν p) (U.V → K) (V.V → K)) where
  L : Letter.{0} (matrixTable d) (read b)
  J : Letter.{0} (matrixTable d) (read b)
  l : Form b hb L
  r : Form b hb J
  src : ((L.V × U.V) → K) ≃ₗ[K] S.V
  tgt : ((V.V × J.V) → K) ≃ₗ[K] S.W
  src_nat : ∀ f l x, S.A.op f (src (cc L.V U.V (l ⊗ₜ[K] x))) = src (cc L.V U.V (l ⊗ₜ[K] f x))
  tgt_nat : ∀ f x r, S.B.op f (tgt (cc V.V J.V (x ⊗ₜ[K] r))) = tgt (cc V.V J.V (f x ⊗ₜ[K] r))
  joint : ∀ z, S.a (TensorProduct.congr src tgt z) =
    M.alpha ((l.tensor u).tensor (v.tensor r)) (cc (L.V × U.V) (V.V × J.V) z)
  ref : ∀ z, S.r (tgt z) = M.alpha (v.tensor r) z
end LeanK6.Power.Half.Double.Forgotten

end
