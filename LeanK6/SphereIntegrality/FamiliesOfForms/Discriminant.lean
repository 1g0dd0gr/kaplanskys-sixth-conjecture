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
public import LeanK6.SphereIntegrality.ComplexAnalysis.Interpolate
public import Mathlib.Topology.Baire.CompleteMetrizable
public import LeanK6.SphereIntegrality.FamiliesOfForms.FormFamily

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

theorem generic_eval [FiniteDimensional ℂ E] {ι : Type} [Finite ι]
    {ξ : ι → FormSpace E} (t : Function.Injective ξ) :
    ∃ b : E, Function.Injective (fun i => ξ i b) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  let J := {p : ι × ι // p.1 ≠ p.2}
  let s : J → Set E := fun p => {b | ξ p.val.1 b ≠ ξ p.val.2 b}
  have op (p) : IsOpen (s p) := isOpen_ne_fun (ξ _).continuous (ξ _).continuous
  have d (p) : Dense (s p) := by
    intro b
    apply mem_closure_iff_frequently.mpr
    by_contra h
    apply p.property
    apply t
    ext w
    exact sub_eq_zero.mp (Hol.ident (f := fun z => ξ p.val.1 z - ξ p.val.2 z)
      convex_univ (fun z _ => (Hol.clm _).sub (Hol.clm _)) (mem_univ b) (mem_univ w)
      ((not_frequently.mp h).mono fun _ r => sub_eq_zero.mpr (not_not.mp r)))
  obtain ⟨b,a⟩ := (dense_iInter_of_isOpen op d).nonempty
  exact ⟨b,fun i j k => by_contra fun e => (mem_iInter.mp a ⟨(i,j),e⟩) k⟩

def mixed (A : FormFamily E) (v : E) (H : A.Values ℂ) (x : E) : ℕ → ℂ :=
  sums (A.eval v x) ((fun i => (A.m x i : ℂ)) * H x)

def purePowers (A : FormFamily E) (v : E) (x : E) : ℕ → ℂ :=
  sums (A.eval v x) fun i => (A.m x i : ℂ)

theorem hol_pure (a : A.Holomorphic) (m : x ∈ A.U) (v : E) (j : ℕ) :
    Hol (fun y => A.purePowers v y j) x := by
  apply (Hol.of_on (a.powers j (fun _ => v)) (A.op.mem_nhds m)).congr
  refine .of_forall fun y => ?_
  simp only [purePowers,sums,trace,monomial,eval,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin]

theorem hol_mixed (a : A.Holomorphic) (m : x ∈ A.U) (v w : E) (j : ℕ) :
    Hol (fun y => A.mixed v (A.eval w) y j) x := by
  have h := Hol.of_on (a.powers (j+1) (Fin.cons w (fun _ => v))) (A.op.mem_nhds m)
  apply h.congr
  refine .of_forall fun y => ?_
  simp only [mixed,sums,Pi.mul_apply,trace,monomial,eval,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

structure Data (A : FormFamily E) where
  U : Set E
  op : IsOpen U
  cv : Convex ℝ U
  sub : U ⊆ A.U
  hol : A.Holomorphic
  n : ℕ
  v : E
  le : ∀ x ∈ U, Fintype.card (A.ι x) ≤ n
  witness : ∃ x ∈ U, Fintype.card (A.ι x) = n ∧ Function.Injective (A.eval v x)

theorem data [FiniteDimensional ℂ E] (k : A.Holomorphic) (h : p ∈ A.U) :
    ∃ D : Data A, p ∈ D.U := by
  obtain ⟨R,t,u⟩ := Metric.mem_nhds_iff.mp (A.op.mem_nhds h)
  let P := fun n => ∃ x ∈ ball p R, Fintype.card (A.ι x) = n
  obtain ⟨w,b,q⟩ := Nat.findGreatest_spec (P := P) (A.card_le p) ⟨p,mem_ball_self t,rfl⟩
  obtain ⟨v,g⟩ := generic_eval (A.inj w (u b))
  exact ⟨⟨ball p R,isOpen_ball,convex_ball _ _,u,k,_,v,fun x y => le_of_not_gt
    fun e => Nat.findGreatest_is_greatest e (A.card_le x) ⟨x,y,rfl⟩,w,b,q,g⟩,mem_ball_self t⟩

namespace Data
variable (D : Data A)

def det (x : E) := (hankel D.n (A.purePowers D.v x)).det

def good := {x ∈ D.U | D.det x ≠ 0}

theorem hol_det (m : x ∈ D.U) : Hol D.det x :=
  hol_hankel (hol_pure D.hol (D.sub m) D.v) D.n

theorem open_good : IsOpen D.good := by
  apply isOpen_iff_mem_nhds.mpr
  intro y m
  exact inter_mem (D.op.mem_nhds m.1) ((D.hol_det m.1).cont.eventually_ne m.2)

theorem sample : ∃ x ∈ D.U, D.det x ≠ 0 := by
  obtain ⟨x,m,l,k⟩ := D.witness
  exact ⟨x,m,(hankel_exact l).mpr ⟨k,fun i => Nat.cast_ne_zero.mpr (A.pos x i).ne'⟩⟩

theorem freq (m : x ∈ D.U) : ∃ᶠ y in 𝓝 x, y ∈ D.good := by
  obtain ⟨z,a,b⟩ := D.sample
  by_contra n
  apply b
  refine Hol.ident D.cv (fun _ t => D.hol_det t) m a ?_
  filter_upwards [not_frequently.mp n,D.op.eventually_mem m] with y l u
  exact by_contra fun d => l ⟨u,d⟩

theorem card (m : x ∈ D.good) : Fintype.card (A.ι x) = D.n :=
  le_antisymm (D.le _ m.1) (hankel_rank m.2)

theorem inj (m : x ∈ D.good) : Function.Injective (A.eval D.v x) :=
  ((hankel_exact (D.card m)).mp m.2).1

theorem mem (m : x ∈ D.good) : x ∈ A.U := D.sub m.1

end Data
end FormFamily

end Tilt
end SphereIntegrality
end
