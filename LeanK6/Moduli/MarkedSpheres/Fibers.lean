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

public import LeanK6.Moduli.MarkedSpheres.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree
variable {C D : Tree m} {w : C.Weights r}

def Descends (_h : C.Contraction D) (w : C.Weights r) : Prop :=
  ∀ S : C.Node, S.val.val ∉ D.vertices → w.1 S.val = w.1 (C.parent S)

theorem descends_dim (h : C.Contraction D) (hw : Descends h w)
    {T : Cluster m} {i j : Fin m} (f : D.Fork T i j)
    (U : C.Vertex) (le : U.val ⊆ T) (a : i ∈ U.val) (b : j ∈ U.val) :
    w.1 U = w.1 ⟨T,h f.vertex⟩ := by
  by_cases v : U.val ∈ D.vertices
  · exact congrArg w.1 (Subtype.ext (Subset.antisymm le (f.le v a b)))
  have lt : U.val ⊂ T := ssubset_of_subset_of_ne le (fun e => v (e.symm ▸ f.vertex))
  let S : C.Node := ⟨U,fun e => lt.2 (by rw [e];exact subset_univ _)⟩
  have up : U.val ⊂ (C.parent S).val := C.parent_above S
  exact (hw S v).trans (descends_dim h hw f (C.parent S)
    (C.parent_le S (T:=⟨_,h f.vertex⟩) lt) (up.1 a) (up.1 b))
termination_by m - U.val.card
decreasing_by
  have h₁ := card_lt_card up
  have h₂ := card_le_univ (C.parent S).val
  rw [Fintype.card_fin] at h₂
  change m - (C.parent S).val.card < m - U.val.card
  omega

theorem descends_phase (h : C.Contraction D) (hw : Descends h w) {T : Cluster m}
    {i j : Fin m} (f : D.Fork T i j) :
    (C.install r w).val i j = w.1 ⟨T,h f.vertex⟩ := by
  have g := C.fork f.ne
  rw [install_edge w g]
  exact descends_dim h hw f _ (g.le (h f.vertex) f.left f.right) g.left g.right

theorem descends_constant (h : C.Contraction D) (hw : Descends h w) : ByComponent D (C.install r w) :=
  fun f g => (descends_phase h hw f).trans (descends_phase h hw g).symm

variable [NeZero r] {x : Stable m r}

theorem rotation_fix (h : x ∈ C.vicinity) (w : C.Weights r)
    (eq : C.parameters (rotate (C.install r w) x) = C.parameters x) :
    rotate (C.install r w) x = x := by
  change C.Contraction (reconstruct x) at h
  apply fix_of_constant (reconstruct_coord x).symm
  apply descends_constant h
  intro V gone
  have p := (axis V).rotate_parameter (x:=x) h w
  have n := ((axis V).vanishes (x:=x) h).not.mpr gone
  have t : (w.1 V.val / w.1 (C.parent V)).val.val = 1 :=
    mul_right_cancel₀ n (p.symm.trans ((congrFun eq V).trans (one_mul _).symm))
  exact div_eq_one.mp (Subtype.ext (Units.ext t))

end Tree

end LeanK6.Divisibility.Moduli
end
