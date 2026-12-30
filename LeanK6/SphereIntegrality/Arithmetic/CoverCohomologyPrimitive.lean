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

public import LeanK6.SphereIntegrality.Arithmetic.TracePaths

@[expose] public section

/-! # Recovering the group cohomology class from local primitives

The differences of affine primitives on overlaps are flat sections of
the original local system. A Čech coboundary supplies linear corrections,
so the corrected primitives agree on overlaps. Parallel transport along
paths then gives a common fixed point at the basepoint.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
open Atlas Set Filter Topology
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 145000

variable {X Y I A K V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Field K] [AddCommGroup V] [Module K V]
    (D : Charts X (V ≃ₗ[K] V) I) {o : X}

private theorem flat_steps {O : Set X} {f : X → V} (hf : Flat D O f)
    (p : unitInterval → X) (hp : Continuous p) (h : ∀ t, p t ∈ O)
    {l r : unitInterval} {g : V ≃ₗ[K] V} (t : D.Transit p l r g) :
    g (f (p r)) = f (p l) := by
  induction t with
  | @piece i l r le sub =>
    have e : D.g i (p l) (f (p l)) = D.g i (p r) (f (p r)) := by
      refine (isPreconnected_Icc (a := l) (b := r)).induction₂
        (fun u v => D.g i (p u) (f (p u)) = D.g i (p v) (f (p v)))
        ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm)
        (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
      intro u hu
      have a := (hp.continuousAt (x := u)).eventually (hf i _ (h u) (sub u hu))
      exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds a)
        fun _ z => z.symm
    change (D.g i (p l)).symm (D.g i (p r) _) = _
    rw [← e,LinearEquiv.symm_apply_apply]
  | @join l m r g h _ _ a b =>
    change g (h _) = _
    rw [b,a]

theorem transport_of_flat {O : Set X} {f : X → V} (hf : Flat D O f)
    {x y : X} (q : Path x y) (h : ∀ t, q t ∈ O) : D.T q (f y) = f x := by
  simpa only [Path.source,Path.target] using flat_steps D hf q q.continuous h (D.reads q)

theorem flat_of_transport [LocallyPathConnectedSpace X] {O : Set X} (op : IsOpen O)
    (f : X → V)
    (h : ∀ {x y : X} (q : Path x y), (∀ t, q t ∈ O) → D.T q (f y) = f x) :
    Flat D O f := by
  intro i x hx hi
  obtain ⟨U,⟨m,s⟩,l⟩ := (path_connected_basis x).mem_iff.mp
    ((op.inter (D.op i)).mem_nhds (show x ∈ O ∩ D.U i from ⟨hx,hi⟩))
  filter_upwards [m] with y hy
  obtain ⟨q,b⟩ := s.joinedIn x (mem_of_mem_nhds m) y hy
  have e := h q (fun t => (l (b t)).1)
  rw [D.in_chart q i (fun t => (l (b t)).2)] at e
  change (D.g i x).symm (D.g i y (f y)) = f x at e
  exact (D.g i x).symm_apply_eq.mp e

variable (a : ∀ x : X, Path o x) (P : Period K (FundamentalGroup X o) V)

def difference (u v : X → V) (x : X) : V := (D.T (a x)).symm (u x - v x)

theorem flat_difference [LocallyPathConnectedSpace X]
    (lin : P.T = Changes.algebra D o) {O R : Set X} (op : IsOpen (O ∩ R))
    {u v : X → V} (hu : Primitive a P O u) (hv : Primitive a P R v) :
    Flat D (O ∩ R) (difference D a u v) := by
  apply flat_of_transport D op
  intro x y q h
  apply (D.T (a x)).injective
  apply ((Module.End.isUnit_iff _).mp ((Group.isUnit (loop a q)).map P.T)).injective
  rw [linear_transport a P D lin]
  unfold difference
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    ← hu q (fun t => (h t).1),← hv q (fun t => (h t).2)]
  simp only [Period.act,map_sub,add_sub_add_right_eq_sub]

theorem correct (lin : P.T = Changes.algebra D o) {O : Set X}
    {u v : X → V} (hu : Primitive a P O u) (hv : Flat D O v) :
    Primitive a P O (fun x => u x - D.T (a x) (v x)) := by
  intro x y q h
  have e := linear_transport a P D lin q (v y)
  rw [transport_of_flat D hv q h] at e
  change P.T _ (u x - _) + P.b _ = u y - _
  rw [map_sub,e,← hu q h]
  unfold Period.act
  abel

variable (j : C(X,Y)) (U : Cover Y A)

theorem patches [LocallyPathConnectedSpace X] (lin : P.T = Changes.algebra D o)
    (u : A → X → V) (hu : ∀ i, Primitive a P (j ⁻¹' U.O i) (u i)) :
    Changes D j U (fun i k => difference D a (u i) (u k)) := by
  refine ⟨fun i k => flat_difference D a P lin
    (((U.op i).preimage j.continuous).inter ((U.op k).preimage j.continuous)) (hu i) (hu k),?_⟩
  intro i k l x _ _ _
  unfold difference
  rw [← map_add,sub_add_sub_cancel]

theorem glue [LocallyPathConnectedSpace X] (lin : P.T = Changes.algebra D o)
    (u : A → X → V) (hu : ∀ i, Primitive a P (j ⁻¹' U.O i) (u i))
    (zero : Subsingleton (H1 D j U)) :
    ∃ s, Primitive a P Set.univ s := by
  obtain ⟨v,hv,e⟩ := (vanishes_iff D j U).mp zero _ (patches D a P j U lin u hu)
  choose pick hit using U.fills
  let f (i : A) (x : X) := u i x - D.T (a x) (v i x)
  let s (x : X) := f (pick (j x)) x
  have agree (i : A) (x : X) (hx : j x ∈ U.O i) : s x = f i x := by
    have eq := congrArg (D.T (a x)) (e _ _ x (hit (j x)) hx)
    unfold difference at eq
    rw [LinearEquiv.apply_symm_apply,map_sub] at eq
    unfold s f
    rw [← sub_add_cancel (u (pick (j x)) x) (u i x),eq]
    abel
  refine ⟨s,?_⟩
  intro x y q _
  apply PathClasses.path_induction (U.pull j).O (U.pull j).op (U.pull j).fills
    (fun {x y} q => P.act (loop a q) (s x) = s y) ?_ ?_ ?_ q
  · intro x y q i h
    have k := Set.range_subset_iff.mp h
    rw [agree i x (by simpa using! k 0),agree i y (by simpa using! k 1)]
    exact correct D a P lin (hu i) (hv i) q k
  · intro x y z p q hp hq
    rw [loop_join,P.act_mul,hp,hq]
  · intro x y p q h hp
    rwa [loop_hom a h] at hp

end LeanK6.PeriodMaps.Sphere.LocalSystems.Edge.Based
end
