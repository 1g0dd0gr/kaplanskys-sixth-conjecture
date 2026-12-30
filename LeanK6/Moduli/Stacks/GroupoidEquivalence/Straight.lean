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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.References

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.GroupoidEquivalence
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Orbifold.Atlas} {M : Cover} [TopologicalSpace M.space]

open LeanK6.PeriodMaps.Atlas
namespace Bridge
variable (P : Bridge A M) {x y z : P.X} {a b c : A.Obj}

namespace Windows
variable {P} (W : P.Windows) {i j : M.space}

variable [SimplyConnectedSpace M.space] [LocallyPathConnectedSpace M.space] (o : M.space)

def flat (s t : M.space) : P.pt (P.atSpace s) ⟶ P.pt (P.atSpace t) :=
  Groupoid.inv (W.frame o s) ≫ (W.holonomy o).T (PathConnectedSpace.somePath s t) ≫ W.frame o t

theorem flat_path {s t : M.space} (p : Path s t) :
    W.flat o s t = Groupoid.inv (W.frame o s) ≫ (W.holonomy o).T p ≫ W.frame o t := by
  obtain ⟨q⟩ := SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath s t) p
  rw [flat,(W.holonomy o).hom q]

theorem flat_comp (s t u : M.space) :
    W.flat o s t ≫ W.flat o t u = W.flat o s u := by
  let p := PathConnectedSpace.somePath s t
  let q := PathConnectedSpace.somePath t u
  rw [W.flat_path o (p.trans q),(W.holonomy o).read_trans,W.flat_path o p,W.flat_path o q]
  simp only [Category.assoc,Groupoid.inv_eq_inv,IsIso.hom_inv_id_assoc]
  rw [← Category.assoc ((W.holonomy o).T p)]
  rfl

theorem flat_step {s t : M.space} (h : s ∈ W.U i) (k : t ∈ W.U i) :
    W.flat o s t = W.step h k := by
  have := W.simple i
  obtain ⟨p,hp⟩ := (isPathConnected_iff_pathConnectedSpace.mpr inferInstance).joinedIn s h t k
  rw [W.flat_path o p,(W.holonomy o).in_chart _ i hp]
  change Groupoid.inv (W.frame o s) ≫
    (Groupoid.inv (W.gauge o i s) ≫ W.gauge o i t) ≫ W.frame o t = _
  rw [gauge,gauge,← W.reach_step o h k]
  simp only [Groupoid.inv_eq_inv,IsIso.inv_comp,IsIso.inv_inv,Category.assoc,
    IsIso.inv_hom_id_assoc,IsIso.inv_hom_id,Category.comp_id]

theorem flat_self (s : M.space) : W.flat o s s = 𝟙 _ :=
  (W.flat_step o (W.mem s) (W.mem s)).trans (W.edge_self _)

def straight (x y : P.X) : P.pt x ⟶ P.pt y :=
  P.connect (P.over_space (P.over x)).symm ≫ W.flat o (P.over x) (P.over y) ≫
    P.connect (P.over_space (P.over y))

theorem straight_comp (x y z : P.X) :
    W.straight o x y ≫ W.straight o y z = W.straight o x z := by
  simp only [straight,Category.assoc]
  rw [← Category.assoc (P.connect (P.over_space _)),P.connect_comp,P.connect_self,
    Category.id_comp,← Category.assoc (W.flat _ _ _),W.flat_comp]

theorem straight_edge (h : P.over x ∈ W.U i) (k : P.over y ∈ W.U i) :
    W.straight o x y = W.edge h k := by
  rw [straight,W.flat_step o h k,step,← W.edge_same h (W.mem_over h),
    ← W.edge_same (W.mem_over k) k,W.edge_comp,W.edge_comp]

theorem straight_same (h : P.over x = P.over y) : W.straight o x y = P.connect h :=
  (W.straight_edge o (W.mem (P.over x)) (show P.over y ∈ W.U (P.over x) by rw [← h];exact W.mem _)).trans
    (W.edge_same _ _ h)

theorem straight_self (x : P.X) : W.straight o x x = 𝟙 _ :=
  (W.straight_same o (x:=x) rfl).trans (P.connect_self x)

theorem straight_arc (p : Path x y) : W.straight o x y = P.arc p := by
  refine PathClasses.path_induction (fun i => P.over ⁻¹' W.U i) (fun i => (W.op i).preimage P.over.continuous)
    (fun x => ⟨_,W.mem (P.over x)⟩) (fun {x y} q => W.straight o x y = P.arc q) ?_ ?_ ?_ p
  · intro x y q i h
    have a : P.over x ∈ W.U i := h ⟨0,q.source⟩
    have b : P.over y ∈ W.U i := h ⟨1,q.target⟩
    exact (W.straight_edge o a b).trans (W.edge_arc q a b
      (by rintro _ ⟨t,rfl⟩;exact h (mem_range_self t)))
  · intro x y z q r h k
    rw [P.arc_trans,← h,← k,W.straight_comp]
  · exact fun _ _ h k => k.trans (P.arc_congr h)

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

