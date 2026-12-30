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
public import LeanK6.TensorNorms.SimultaneousBounds.Operations
public import LeanK6.TensorNorms.TensorWords.StructuralMorphisms

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Simple LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open LeanK6.Ultra LeanK6.Orthogonal Module Matrix
open LeanK6.Ribbon LeanK6.IntegralTensors.Orbit
open scoped Kronecker TensorProduct

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option maxRecDepth 4800

variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (Local p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {N : ℕ} {r : NormFamily b hb}
    {X Y U V W Z : Letter.{0} t (read b)}
local notation "K" => Local p

structure Structural
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (N : ℕ) (r : NormFamily b hb) : Prop where
  hN : N ≠ 0
  norm : ∀ {U V} (u : Form b hb U) (v : Form b hb V), IsNorm (ν p) (r u v)
  trace : TraceMinimum r N
  sums : SumMinimum r
  integral : ∀ {I J : Type} {C : I → Color b hb} {l m : J → List I}
    {a : Coefficient (fun i => (C i).d) l m → K}, TensorContractions.Operations hs N C l m a →
    (∀ i, Simultaneous.Adapted r (C i)) → ∀ c, 0 ≤ ν p (a c)

theorem Simultaneous.structural (h : Simultaneous hs N r) : Structural hs N r where
  hN := h.hN
  norm := h.norm
  trace := h.trace
  sums := h.sums
  integral := h.operations

namespace Structural
variable (h : Structural hs N r)

include h

theorem free {u : Form b hb U} {v : Form b hb V} {g : Matrix V.V U.V K}
    (q : Ribbon.Free hs u v g) : Supported r u v g := by
  have hg := LeanK6.AllWords.legal b hb hs q
  obtain ⟨A,hA⟩ := (h.norm u v).basis (local_balls p) (ν_surjective p)
  let C : Unit → Color b hb := fun _ => color u v A
  let d : Unit → ℕ := fun i => (C i).d
  let a : Coefficient d (fun _ : Unit => []) (fun _ => [()]) → K :=
    fun c => A.repr ⟨g,hg⟩ (c.2.1 0)
  have op : TensorContractions.Operations hs N C (fun _ : Unit => []) (fun _ => [()]) a :=
    fun _ => .basic (.constant u v g hg q A)
  refine ⟨hg,(hA _ _).mpr fun i => ?_⟩
  exact h.integral op (fun _ => hA) ⟨(),splitHead d () [] (i,fun z => z.elim0),fun z => z.elim0⟩

theorem binary (x : Form b hb X) (y : Form b hb Y)
    (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) (z : Form b hb Z)
    (F : Maps X Y →ₗ[K] Maps U V →ₗ[K] Maps W Z)
    (operation : ∀ {i j k} (A : Basis (Fin i) K (Maps X Y)) (B : Basis (Fin j) K (Maps U V))
      (D : Basis (Fin k) K (Maps W Z)), TensorContractions.Operation hs N
        [color x y A, color u v B] [color w z D]
        (fun a c => D.repr (F (A (c 0)) (B (c 1))) (a 0)))
    (f : Maps X Y) (g : Maps U V) :
    r x y f + r u v g ≤ r w z (F f g) := by
  obtain ⟨A,hA⟩ := (h.norm x y).basis (local_balls p) (ν_surjective p)
  obtain ⟨B,hB⟩ := (h.norm u v).basis (local_balls p) (ν_surjective p)
  obtain ⟨D,hD⟩ := (h.norm w z).basis (local_balls p) (ν_surjective p)
  let C : Option Bool → Color b hb
    | none => color w z D
    | some false => color x y A
    | some true => color u v B
  let d : Option Bool → ℕ := fun i => (C i).d
  have adapted : ∀ i, Simultaneous.Adapted r (C i)
    | none => hD
    | some false => hA
    | some true => hB
  let l := fun _ : Unit => [some false,some true]
  let m := fun _ : Unit => [(none : Option Bool)]
  let a : Coefficient d l m → K := fun c => D.repr (F (A (c.2.2 0)) (B (c.2.2 1))) (c.2.1 0)
  have op : TensorContractions.Operations hs N C l m a := fun _ => operation A B D
  refine hB.map_estimate (h.norm w z) (F f) _ (fun j => ?_) g
  refine hA.contraction (h.norm w z) (F.flip (B j)) (fun i => ?_) f
  refine (hD _ _).mpr fun k => ?_
  exact h.integral op adapted ⟨(),splitHead d none [] (k,fun t => t.elim0),
    splitHead d (some false) [some true] (i,splitHead d (some true) [] (j,fun t => t.elim0))⟩

def central : Central b hb N where
  hN := h.hN
  r := r
  norm := h.norm
  gap u v e he := TraceMinimum.gap u v h.trace h.norm e he
  comp u v w g f :=
    h.binary v w u v u w
      (LinearMap.mk₂ K (fun x y => ⟨x.val * y.val, Maps.comp x.property y.property⟩)
        (fun x y z => Subtype.ext (Matrix.add_mul x.val y.val z.val))
        (fun c x y => Subtype.ext (Matrix.smul_mul c x.val y.val))
        (fun x y z => Subtype.ext (Matrix.mul_add x.val y.val z.val))
        (fun c x y => Subtype.ext (Matrix.mul_smul x.val c y.val)))
      (fun A B C => .basic (.comp u v w A B C)) g f
  tensor u v w z f g :=
    h.binary u v w z (u.tensor w) (v.tensor z)
      (LinearMap.mk₂ K (fun x y => ⟨x.val ⊗ₖ y.val, Maps.tensor b hb x.property y.property⟩)
        (fun x y z => Subtype.ext (Matrix.add_kronecker x.val y.val z.val))
        (fun c x y => Subtype.ext (Matrix.smul_kronecker c x.val y.val))
        (fun x y z => Subtype.ext (Matrix.kronecker_add x.val y.val z.val))
        (fun c x y => Subtype.ext (Matrix.kronecker_smul c x.val y.val)))
      (fun A B C => .basic (.tensor u v w z A B C)) f g

section Sums
variable {n : ℕ} {A : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (A i))

theorem sum_identity :
    0 ≤ r (.sum u) (.sum u) ⟨1, Maps.ident (State.sumWord A)⟩ := by
  rw [h.sums.both]
  refine Finset.le_inf fun j _ => Finset.le_inf fun i _ => ?_
  by_cases hi : i = j
  · subst j
    obtain ⟨h₁,h₂⟩ := h.free (.ident (u i))
    have eq : LeanK6.AllWords.entry ⟨1, Maps.ident (State.sumWord A)⟩ i i = ⟨1,h₁⟩ :=
      Subtype.ext (by simp only [LeanK6.AllWords.entry,Matrix.mul_one,Site.cell_same])
    rwa [eq]
  · have eq : LeanK6.AllWords.entry ⟨1, Maps.ident (State.sumWord A)⟩ j i = 0 :=
      Subtype.ext (by simp only [LeanK6.AllWords.entry,Matrix.mul_one,Site.cell_diff A j i hi]; rfl)
    rw [eq,(h.norm _ _).zero]
    exact le_top

theorem sum_inclusion (i : Fin n) : Supported r (u i) (.sum u) (insertCell A i) := by
  have hi := h.sum_identity u
  rw [h.sums.source] at hi
  have he : column ⟨1, Maps.ident (State.sumWord A)⟩ i = ⟨_,insert_maps A i⟩ :=
    Subtype.ext (Matrix.one_mul _)
  exact ⟨_,(hi.trans (Finset.inf_le (Finset.mem_univ i))).trans_eq
    (congrArg (r (u i) (.sum u)) he)⟩

theorem sum_projection (i : Fin n) : Supported r (.sum u) (u i) (removeCell A i) := by
  have hi := h.sum_identity u
  rw [h.sums.target] at hi
  have he : row ⟨1, Maps.ident (State.sumWord A)⟩ i = ⟨_,remove_maps A i⟩ :=
    Subtype.ext (Matrix.mul_one _)
  exact ⟨_,(hi.trans (Finset.inf_le (Finset.mem_univ i))).trans_eq
    (congrArg (r (.sum u) (u i)) he)⟩

end Sums

theorem ribbon : h.central.Ribbon hs where
  ident u := h.free (.ident u)
  inc u i := h.sum_inclusion u i
  proj u i := h.sum_projection u i
  assoc u v w := ⟨h.free (.assoc u v w),h.free (.assocInv u v w)⟩
  lunit u := ⟨h.free (.lunit u),h.free (.lunitInv u)⟩
  runit u := ⟨h.free (.runit u),h.free (.runitInv u)⟩
  dunit := ⟨h.free .dunit,h.free .dunitInv⟩
  reverse u v := ⟨h.free (.reverse u v),h.free (.reverseInv u v)⟩
  pivot u := ⟨h.free (.pivot u),h.free (.pivotInv u)⟩
  braid u v := h.free (.braid u v)
  unbraid u v := h.free (.unbraid u v)
  cup u := h.free (.cup u)
  cupLeft u := h.free (.cupLeft u)
  capLeft u := h.free (.capLeft u)
  cap u := h.free (.cap u)

end Structural

end LeanK6.Divisibility.SimpleWords
end
