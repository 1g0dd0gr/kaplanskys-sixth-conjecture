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

public import LeanK6.TensorNorms.Filtrations.Admissible
public import LeanK6.TensorNorms.FusionNorms.Contraction
public import LeanK6.TensorNorms.FusionNorms.Bending

@[expose] public section

/-!
# Admissible insertion and projection on words in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord

noncomputable section
set_option maxHeartbeats 245000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
set_option synthInstance.maxSize 8192
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D E U V : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
local notation "cf" => Cross.coord F
theorem coil_at (i j : A) : cf A A (Gate.coil F A) (i,j) = (1 : Matrix A A F) i j := by
  simp only [Gate.coil,map_sum,Finset.sum_apply,Cross.coord_tmul,Coev.dual_apply]
  simp [Basis.dualBasis_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,ite_mul,eq_comm]

theorem coil_vec (A : Type) [Fintype A] [DecidableEq A] :
    Duality.cup F A *ᵥ (fun _ => 1) = cf A A (Gate.coil F A) := by
  funext ⟨i,j⟩
  simp [Matrix.mulVec,dotProduct,Duality.cup,Duality.cap,coil_at]

def joinMatrix (F A B : Type) [Field F] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    Matrix ((A × A) × B) B F :=
  (Duality.cup F A ⊗ₖ (1 : Matrix B B F)) * perm F (Equiv.punitProd B).symm

theorem join_vec (A : Type) [Fintype A] [DecidableEq A] (x : B → F) :
    joinMatrix F A B *ᵥ x = cf _ _ (cf A A (Gate.coil F A) ⊗ₜ[F] x) := by
  have q : relabel F (Equiv.punitProd B).symm x = cf Unit B ((fun _ => (1 : F)) ⊗ₜ[F] x) := by
    funext ⟨i,j⟩
    rw [Cross.coord_tmul,one_mul]
    rfl
  rw [joinMatrix,← Matrix.mulVec_mulVec,relabel_vec,q,Regular.kronecker_vector,coil_vec,Matrix.one_mulVec]

end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 82000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
set_option synthInstance.maxSize 8192
namespace Rack
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    {T : Type} [AddCommGroup T] [Module (Local p) T] (s : (L.V → Local p) ⊗[Local p] (Z₀.V → Local p) ≃ₗ[Local p] T)
    (l : Form b hb Λ L) (d₀ : Form b hb Λ D) (j : Form b hb Λ J) (z : Form b hb Λ Z₀) (u : Form b hb Λ P)
local notation "cc" => Cross.coord K
local notation "θ" => warp D.V J.V s
local notation "γ" => Gate.Thick (D.V → K) (J.V → K) hg
local notation "ϑ" => Gate.Thin (D.V → K) (J.V → K) hg
local notation "entry₀" => Gate.inside (D.V → K) (J.V → K)
local notation "bridge" => Gate.border (D.V → K) (J.V → K) hg
local notation "wt" => mass hg s l d₀ j z M hs u

include R in
theorem insertable (i : ℕ) : Gain 0 (wt i) (wt (i+1))
    (TensorProduct.map LinearMap.id (entry₀ (Gate.joinAt hg i))) := by
  apply carry R hg s l d₀ j z u i (i+1) _ (joinMatrix K P.V (pw i).V) 0
  · rw [WithTop.coe_zero]
    exact ((R.cupLeft u).place (R.ident (power hs u i))).stitch (R.lunit (power hs u i)).2
  · intro x
    exact join_vec P.V (P₁ i x)

include hq balls full u in
theorem projection (M : Forgotten b hb Λ) (i : ℕ) :
    ∃ r : ((site hg).power i).V →ₗ[K] ((site hg).power i).U,
      r.comp ((site hg).power i).j = LinearMap.id ∧
      ∃ m : Matrix (pw i).V (pw i).V K,
        M.Cost (power hs u i) (power hs u i) m ((-M.C : ℝ) : WithTop ℝ) ∧
        ∀ x, m *ᵥ P₁ i x = P₁ i (((site hg).power i).j (r x)) := by
  let t := Site.embed b hb hs P hg i
  have ht : Supported (pw i).R (LinearMap.range t) := by
    rintro a _ ⟨x,rfl⟩
    exact Site.stable b hb hs P C hq hg i a x
  obtain ⟨e,he,hit,fix⟩ := M.projection (power hs u i) _ ht balls full
  obtain ⟨r,hrest,eq⟩ := Site.cut_inverse t (Site.mono b hb hs P hg i) e.val.mulVecLin hit fix
  refine ⟨r.comp (P₁ i).toLinearMap,?_,e.val,⟨e.property,?_⟩,?_⟩
  · rw [LinearMap.comp_assoc]
    exact hrest
  · have h := add_le_add (le_refl ((-M.C : ℝ) : WithTop ℝ)) he
    rwa [add_zero,← add_assoc,← WithTop.coe_add,neg_add_cancel,WithTop.coe_zero,zero_add] at h
  · intro x
    exact (LinearMap.congr_fun eq (P₁ i x)).symm

include R hq balls full in
theorem projectable (n : ℕ) :
    ∃ r : γ n →ₗ[K] ϑ n, r.comp (bridge n) = LinearMap.id ∧
      Gain (-M.C) (wt n) (wt n) (TensorProduct.map LinearMap.id ((bridge n).comp r)) := by
  obtain ⟨r,hrest,m,hm,he⟩ := projection C hq hg balls full u M n (hs := hs)
  refine ⟨entry₀ r,?_,?_⟩
  · rw [Gate.border,Gate.inside_comp,hrest,Gate.inside_id]
  · rw [Gate.border,Gate.inside_comp]
    exact carry R hg s l d₀ j z u n n _ m _ hm he

end Rack
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 82000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
set_option synthInstance.maxSize 8192
namespace Rack
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    {T : Type} [AddCommGroup T] [Module (Local p) T] (s : (L.V → Local p) ⊗[Local p] (Z₀.V → Local p) ≃ₗ[Local p] T)
    (l : Form b hb Λ L) (d₀ : Form b hb Λ D) (j : Form b hb Λ J) (z : Form b hb Λ Z₀) (u : Form b hb Λ P)
local notation "cc" => Cross.coord K
local notation "θ" => warp D.V J.V s
local notation "γ" => Gate.Thick (D.V → K) (J.V → K) hg
local notation "ϑ" => Gate.Thin (D.V → K) (J.V → K) hg
local notation "entry₀" => Gate.inside (D.V → K) (J.V → K)
local notation "bridge" => Gate.border (D.V → K) (J.V → K) hg
local notation "down₀" => Gate.cutstep (D.V → K) (J.V → K) T hg
local notation "unit₀" => Letter.empty b hb hv
local notation "bay" => pr P Q
local notation "made" => mass hg s l d₀ j z M hs u
local notation "l₀" => (l.tensor d₀)
local notation "L₀" => (pr L D)
open LeanK6.Flag.TensorCut
variable (i : ℕ)
local notation "d₁" => Form.tensor (power hs u i) (j.tensor z)
local notation "D₁" => pr (pw i) (pr J Z₀)
local notation "shift₁" => Bundle.openMat K L.V D.V J.V Z₀.V (P.V × P.V) (Letter.V (pw i))
local notation "shift₀" => Bundle.unitMat K L.V D.V J.V Z₀.V (Letter.V (pw i))

def pen (z : T ⊗[K] ϑ i) :=
  Bundle.carry s D.V J.V (P₁ i) ((site hg).power i).j z

def light (t : T ⊗[K] ϑ i) : Value :=
  made i (TensorProduct.map LinearMap.id (bridge i) t)

def large (t : T ⊗[K] ϑ (i+1)) := shift₁ *ᵥ pen (hs := hs) (hb := hb) hg s (D := D) (J := J) (i+1) t
def small (t : T ⊗[K] ϑ i) := shift₀ *ᵥ pen (hs := hs) (hb := hb) hg s (D := D) (J := J) i t

include R in
theorem big_price (t : T ⊗[K] ϑ (i+1)) :
    M.alpha ((l₀).tensor ((u.tensor (u.dual hs)).tensor d₁))
      (large (hb := hb) (hs := hs) (D := D) (J := J) hg s i t) =
    light (hs := hs) hg s l d₀ j z u (M := M) (i+1) t := by
  let f := (Hop.same R l₀).tensor (Hop.assoc R (u.tensor (u.dual hs)) (power hs u i) (j.tensor z))
  exact f.iso (pen (hs := hs) (hb := hb) hg s (D := D) (J := J) (i+1) t)

include R in
theorem little_price (t : T ⊗[K] ϑ i) :
    M.alpha ((l₀).tensor (.tensor .unit d₁))
      (small (hb := hb) (hs := hs) (D := D) (J := J) hg s i t) =
    light (hs := hs) hg s l d₀ j z u (M := M) i t := by
  let f := (Hop.same R l₀).tensor (Hop.turn (R.lunit d₁).2 (R.lunit d₁).1)
  exact f.iso (pen (hs := hs) (hb := hb) hg s (D := D) (J := J) i t)
end Rack
end LeanK6.Power.Half.Double.Fus.Forgotten

end

noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 82000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag.TensorSlots.Regular.Channels LeanK6.TraceBounds.Center
attribute [local instance] tpFinite
open LeanK6.Flag
set_option synthInstance.maxSize 8192
namespace Rack
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P.V (Local p)} {g : Matrix P.V B (Local p)}
    (C : Action (matrixTable d) (Local p) B) (hq : State.good P.R C q) (hg : q * g = 1)
    (balls : ScalarBalls (ν p)) (full : Function.Surjective (ν p))
local notation "hr" => read_reverse b hb hs
local notation "hv" => read_valid b hb
local notation "P₁" => Layout.powerChart b hb hs P (site hg) (Cross.coord K P.V P.V)
local notation "joint" => Letter.R (State.contra b hb hs P)
open Ribbon
variable {L Z₀ : Letter.{0} (matrixTable d) (read b)}
    {T : Type} [AddCommGroup T] [Module (Local p) T] (s : (L.V → Local p) ⊗[Local p] (Z₀.V → Local p) ≃ₗ[Local p] T)
    (l : Form b hb Λ L) (d₀ : Form b hb Λ D) (j : Form b hb Λ J) (z : Form b hb Λ Z₀) (u : Form b hb Λ P)
local notation "cc" => Cross.coord K
local notation "θ" => warp D.V J.V s
local notation "γ" => Gate.Thick (D.V → K) (J.V → K) hg
local notation "ϑ" => Gate.Thin (D.V → K) (J.V → K) hg
local notation "entry₀" => Gate.inside (D.V → K) (J.V → K)
local notation "bridge" => Gate.border (D.V → K) (J.V → K) hg
local notation "down₀" => Gate.cutstep (D.V → K) (J.V → K) T hg
local notation "unit₀" => Letter.empty b hb hv
local notation "bay" => pr P Q
local notation "made" => mass hg s l d₀ j z M hs u
local notation "l₀" => (l.tensor d₀)
local notation "L₀" => (pr L D)
open LeanK6.Flag.TensorCut
variable (i : ℕ)
local notation "d₁" => Form.tensor (power hs u i) (j.tensor z)
local notation "D₁" => pr (pw i) (pr J Z₀)
local notation "shift₁" => Bundle.openMat K L.V D.V J.V Z₀.V (P.V × P.V) (Letter.V (pw i))
local notation "shift₀" => Bundle.unitMat K L.V D.V J.V Z₀.V (Letter.V (pw i))

include R hq in
theorem bendable (x : Form b hb Λ X) :
    Nonempty (Fold.ScalarBend (M.aux hs x u) q (light (M := M) (hs := hs) hg s l d₀ j z u (i+1))
      (light (M := M) (hs := hs) hg s l d₀ j z u i) (down₀ i)) := by
  refine Fold.mount R C hq hg l₀ d₁ x u _ _ _
    (large (hs := hs) (hb := hb) (D := D) (J := J) hg s i)
    (small (hs := hs) (hb := hb) (D := D) (J := J) hg s i)
    (big_price R hg s l d₀ j z u i) (little_price R hg s l d₀ j z u i) ?_
  intro t
  exact Bundle.coalesce (B := D.V) (C := J.V) s (Site.oneStep b P hg) (Site.rowStep q)
    (Factors.ell q) (P₁ i) ((site hg).power i).j (P₁ (i+1)) ((site hg).power (i+1)).j
    (Gate.dropOne hg i) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) t
end Rack
end LeanK6.Power.Half.Double.Fus.Forgotten

end
