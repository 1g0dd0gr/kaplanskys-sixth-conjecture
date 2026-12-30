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

public import LeanK6.Moduli.Stacks.GroupoidEquivalence.Regional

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

variable {s t u : M.space}

theorem mem_over (h : s ∈ W.U i) : P.over (P.atSpace s) ∈ W.U i := by rwa [P.over_space]

def step (h : s ∈ W.U i) (k : t ∈ W.U i) : P.pt (P.atSpace s) ⟶ P.pt (P.atSpace t) :=
  W.edge (W.mem_over h) (W.mem_over k)

theorem step_mul (h : s ∈ W.U i) (k : t ∈ W.U i) (l : u ∈ W.U i) :
    W.step h k ≫ W.step k l = W.step h l := W.edge_comp _ _ _

theorem step_overlap (h : s ∈ W.U i) (k : t ∈ W.U i)
    (a : s ∈ W.U j) (b : t ∈ W.U j) (d : JoinedIn (W.U i ∩ W.U j) s t) :
    W.step h k = W.step a b := by
  refine W.overlap _ _ _ _ ?_
  rwa [P.over_space,P.over_space]

variable [SimplyConnectedSpace M.space]

include W in
theorem connected (s t : M.space) : Nonempty (P.pt (P.atSpace s) ⟶ P.pt (P.atSpace t)) := by
  refine PathClasses.path_induction W.U W.op (fun x => ⟨x,W.mem x⟩)
    (fun {s t} _ => Nonempty (P.pt (P.atSpace s) ⟶ P.pt (P.atSpace t)))
    ?_ ?_ (fun _ _ _ h => h) (PathConnectedSpace.somePath s t)
  · intro s t p i h
    exact ⟨W.step (h ⟨0,p.source⟩) (h ⟨1,p.target⟩)⟩
  · rintro s t u p q ⟨f⟩ ⟨g⟩
    exact ⟨f ≫ g⟩

variable (o : M.space)

def frame (s : M.space) := (W.connected o s).some

def reach (i s : M.space) : P.pt (P.atSpace o) ⟶ P.pt (P.atSpace s) :=
  if h : s ∈ W.U i then W.frame o i ≫ W.step (W.mem i) h else W.frame o s

theorem reach_step (h : s ∈ W.U i) (k : t ∈ W.U i) :
    W.reach o i s ≫ W.step h k = W.reach o i t := by
  rw [reach,reach,dite_eq_left h,dite_eq_left k,Category.assoc,W.step_mul]

def gauge (i s : M.space) : P.pt (P.atSpace o) ⟶ P.pt (P.atSpace o) :=
  W.reach o i s ≫ Groupoid.inv (W.frame o s)

theorem gauge_over (h : s ∈ W.U i) (k : t ∈ W.U i) (a : s ∈ W.U j)
    (b : t ∈ W.U j) (d : JoinedIn (W.U i ∩ W.U j) s t) :
    W.gauge o i t * (W.gauge o j t)⁻¹ = W.gauge o i s * (W.gauge o j s)⁻¹ := by
  change W.gauge o i t ≫ Groupoid.inv (W.gauge o j t) =
    W.gauge o i s ≫ Groupoid.inv (W.gauge o j s)
  rw [gauge,gauge,gauge,gauge,← W.reach_step o h k,← W.reach_step o a b,W.step_overlap h k a b d]
  simp only [Groupoid.inv_eq_inv,IsIso.inv_comp,IsIso.inv_inv,Category.assoc,
    IsIso.inv_hom_id_assoc,IsIso.hom_inv_id_assoc]

variable [LocallyPathConnectedSpace M.space]

def holonomy : Charts M.space (P.pt (P.atSpace o) ⟶ P.pt (P.atSpace o)) M.space where
  U := W.U
  op := W.op
  cov x := ⟨x,W.mem x⟩
  g := W.gauge o
  trans i j x h k := by
    filter_upwards [pathComponentIn_mem_nhds
      (((W.op i).inter (W.op j)).mem_nhds ⟨h,k⟩)] with t ht
    have u : JoinedIn (W.U i ∩ W.U j) x t := ht
    exact W.gauge_over o h u.target_mem.1 k u.target_mem.2 u

end Windows
end Bridge

end LeanK6.Divisibility.GroupoidEquivalence
end

