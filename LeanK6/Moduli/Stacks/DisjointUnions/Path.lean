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

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Orbifold.Coproduct

open Set Topology
open scoped unitInterval

namespace Part

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)] {i j : ι} {x : X i} {y : X j}

def incl (X : ι → Type) [∀ i, TopologicalSpace (X i)] (i : ι) : C(X i,Σ j, X j) :=
  ⟨Sigma.mk i,continuous_sigmaMk⟩

theorem stays (p : Path (incl X i x) (incl X j y)) (s : I) :
    p s ∈ range (incl X i) :=
  (isPreconnected_range p.continuous).subset_isClopen
    (show IsClopen (range (incl X i)) from ⟨isClosed_range_sigmaMk,isOpen_range_sigmaMk⟩)
    ⟨_,⟨0,p.source⟩,mem_range_self x⟩ (mem_range_self s)

theorem same (p : Path (incl X i x) (incl X j y)) : i = j := by
  obtain ⟨_,e⟩ := stays p 1
  exact congrArg Sigma.fst (e.trans p.target)

theorem same_class (p : Path.Homotopic.Quotient (incl X i x) (incl X j y)) : i = j := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact same p

def retract (x : X i) : C((Σ j, X j), X i) where
  toFun := Function.extend (Sigma.mk i) id (fun _ => x)
  continuous_toFun := by
    apply continuous_sigma
    intro j
    by_cases h : i = j
    · subst j
      simp only [sigma_mk_injective.extend_apply]
      exact continuous_id
    · have h' (z : X j) : ¬∃ a, (Sigma.mk i a : Σ k, X k) = ⟨j,z⟩ :=
        fun ⟨_,e⟩ => h (congrArg Sigma.fst e)
      simp only [Function.extend_apply' _ _ _ (h' _)]
      exact continuous_const

theorem retract_left (x y : X i) : retract x (incl X i y) = y :=
  (sigma_mk_injective (β := X) (i := i)).extend_apply id (fun _ => x) y

variable {z : X i}

def lift (p : Path (incl X i x) (incl X i z)) : Path x z :=
  (p.map (retract x).continuous).cast (retract_left x x).symm (retract_left x z).symm

theorem map_lift (p : Path (incl X i x) (incl X i z)) :
    (lift p).map (incl X i).continuous = p := by
  refine Path.ext (funext fun t => ?_)
  change incl X i (retract x (p t)) = p t
  obtain ⟨a,e⟩ := stays p t
  rw [← e,retract_left]

def extract (p : Path.Homotopic.Quotient (incl X i x) (incl X i z)) :
    Path.Homotopic.Quotient x z :=
  (p.map (retract x)).cast (retract_left x x).symm (retract_left x z).symm

theorem extract_map (p : Path.Homotopic.Quotient x z) :
    extract (p.map (incl X i)) = p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  change Path.Homotopic.Quotient.mk (lift (p.map (incl X i).continuous)) =
    Path.Homotopic.Quotient.mk p
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => retract_left x _))

theorem map_extract (p : Path.Homotopic.Quotient (incl X i x) (incl X i z)) :
    (extract p).map (incl X i) = p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact congrArg Path.Homotopic.Quotient.mk (map_lift p)

end Part

end LeanK6.Divisibility.Orbifold.Coproduct
end
